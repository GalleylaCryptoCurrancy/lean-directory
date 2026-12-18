import FoundraSpendQuota
open LeanSVM LeanSVM.Verify

private abbrev P {α : Type} (m : SolanaM α) (s : SvmState) : Prop :=
  (∃ a s', m s = .ok a s') ∨ ∃ c s', m s = .err c s' ∧ c ≠ 0

private theorem P_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState}
    (hm : P m s) (hf : ∀ a s1, P (f a) s1) : P (m >>= f) s := by
  rcases hm with ⟨a, s1, h⟩ | ⟨c, s1, h, hc⟩
  · rcases hf a s1 with ⟨b, s2, h2⟩ | ⟨c, s2, h2, hc⟩
    · exact Or.inl ⟨b, s2, by simp [Bind.bind, SolanaM.bind, h, h2]⟩
    · exact Or.inr ⟨c, s2, by simp [Bind.bind, SolanaM.bind, h, h2], hc⟩
  · exact Or.inr ⟨c, s1, by simp [Bind.bind, SolanaM.bind, h], hc⟩

private theorem P_pure {α : Type} (a : α) (s : SvmState) : P (SolanaM.pure a) s :=
  Or.inl ⟨a, s, rfl⟩

private theorem P_fail {α : Type} {c : UInt64} (hc : c ≠ 0) (s : SvmState) :
    P (SolanaM.fail c : SolanaM α) s :=
  Or.inr ⟨c, s, rfl, hc⟩

private theorem P_require (cond : Bool) {c : UInt64} (hc : c ≠ 0) (s : SvmState) :
    P (SolanaM.require cond c) s := by
  unfold SolanaM.require
  split
  · exact P_pure _ _
  · exact P_fail hc _

private theorem P_rawLoadU64 (p : Ptr) (s : SvmState) : P (rawLoadU64 p) s :=
  Or.inl ⟨s.readU64 p, s, rfl⟩
private theorem P_rawLoadU8 (p : Ptr) (s : SvmState) : P (rawLoadU8 p) s :=
  Or.inl ⟨s.readU8 p, s, rfl⟩
private theorem P_rawStoreU64 (p : Ptr) (v : UInt64) (s : SvmState) : P (rawStoreU64 p v) s :=
  Or.inl ⟨(), s.writeU64 p v, rfl⟩

private theorem P_nextCursor (acc : AccountView) (s : SvmState) :
    P (AccountView.nextCursor acc) s := by
  unfold AccountView.nextCursor
  apply P_bind (P_rawLoadU8 _ _)
  intro dup s1
  split
  · exact P_bind (P_rawLoadU64 _ _) (fun _ _ => P_pure _ _)
  · exact P_pure _ _

private theorem nextCursor_ok (acc : AccountView) (s : SvmState) :
    ∃ ptr, AccountView.nextCursor acc s = .ok ptr s := by
  unfold AccountView.nextCursor
  simp only [Bind.bind, SolanaM.bind, rawLoadU8]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem skip_ok : ∀ (k : Nat) (n : UInt64), n.toNat = k → ∀ (cursor : Ptr) (s : SvmState),
    ∃ ptr, Input.skipAccounts cursor n s = .ok ptr s := by
  intro k
  induction k with
  | zero =>
    intro n hn cursor s
    have hn0 : n = 0 := UInt64.toNat_inj.mp (by rw [hn]; rfl)
    exact ⟨cursor, by unfold Input.skipAccounts; simp [hn0]⟩
  | succ k ih =>
    intro n hn cursor s
    by_cases hn0 : n = 0
    · subst hn0; simp at hn
    · obtain ⟨next, hnext⟩ := nextCursor_ok cursor s
      have hsub : (n - 1).toNat = k := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hpos : 0 < n.toNat := by
          have : n.toNat ≠ 0 := fun hz => hn0 (UInt64.toNat_inj.mp (by rw [hz]; rfl))
          omega
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1, hn]
        omega
      obtain ⟨ptr, hptr⟩ := ih (n - 1) hsub next s
      exact ⟨ptr, by unfold Input.skipAccounts; simp [hn0, Bind.bind, SolanaM.bind, hnext, hptr]⟩

private theorem P_skipAccounts (cursor : Ptr) (n : UInt64) (s : SvmState) :
    P (Input.skipAccounts cursor n) s := by
  obtain ⟨ptr, h⟩ := skip_ok n.toNat n rfl cursor s
  exact Or.inl ⟨ptr, s, h⟩

private theorem P_pubkeyEq (p1 p2 : Ptr) (s : SvmState) : P (pubkeyEq p1 p2) s := by
  unfold pubkeyEq
  refine P_bind (P_rawLoadU64 _ _) fun _ _ => P_bind (P_rawLoadU64 _ _) fun _ _ => ?_
  split
  · exact P_pure _ _
  refine P_bind (P_rawLoadU64 _ _) fun _ _ => P_bind (P_rawLoadU64 _ _) fun _ _ => ?_
  split
  · exact P_pure _ _
  refine P_bind (P_rawLoadU64 _ _) fun _ _ => P_bind (P_rawLoadU64 _ _) fun _ _ => ?_
  split
  · exact P_pure _ _
  exact P_bind (P_rawLoadU64 _ _) fun _ _ => P_bind (P_rawLoadU64 _ _) fun _ _ => P_pure _ _

private theorem P_requireKeyEq (p1 p2 : Ptr) {c : UInt64} (hc : c ≠ 0) (s : SvmState) :
    P (requireKeyEq p1 p2 c) s := by
  unfold requireKeyEq
  exact P_bind (P_pubkeyEq _ _ _) fun _ _ => P_require _ hc _

private theorem P_requireSigner (acc : AccountView) {c : UInt64} (hc : c ≠ 0) (s : SvmState) :
    P (AccountView.requireSigner acc c) s := by
  unfold AccountView.requireSigner AccountView.isSigner
  exact P_bind (P_bind (P_rawLoadU8 _ _) fun _ _ => P_pure _ _) fun _ _ => P_require _ hc _

private theorem P_requireWritable (acc : AccountView) {c : UInt64} (hc : c ≠ 0) (s : SvmState) :
    P (AccountView.requireWritable acc c) s := by
  unfold AccountView.requireWritable AccountView.isWritable
  exact P_bind (P_bind (P_rawLoadU8 _ _) fun _ _ => P_pure _ _) fun _ _ => P_require _ hc _

private theorem P_requireNonDup (acc : AccountView) {c : UInt64} (hc : c ≠ 0) (s : SvmState) :
    P (AccountView.requireNonDup acc c) s := by
  unfold AccountView.requireNonDup
  exact P_bind (P_rawLoadU8 _ _) fun _ _ => P_require _ hc _

private theorem P_pubkeyCopy (dst src : Ptr) (s : SvmState) : P (pubkeyCopy dst src) s := by
  unfold pubkeyCopy
  refine P_bind (P_rawLoadU64 _ _) fun _ _ => P_bind (P_rawStoreU64 _ _ _) fun _ _ =>
    P_bind (P_rawLoadU64 _ _) fun _ _ => P_bind (P_rawStoreU64 _ _ _) fun _ _ =>
    P_bind (P_rawLoadU64 _ _) fun _ _ => P_bind (P_rawStoreU64 _ _ _) fun _ _ =>
    P_bind (P_rawLoadU64 _ _) fun _ _ => P_rawStoreU64 _ _ _

private theorem P_reserve (budget perRequest reserved expected sequence amount : UInt64)
    (s : SvmState) : P (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) s := by
  by_cases h1 : sequence ≠ expected
  · simp [Foundra.SpendQuota.reserve, h1]; exact P_fail (by decide) _
  by_cases h2 : amount = 0 ∨ perRequest < amount
  · simp [Foundra.SpendQuota.reserve, h1, h2]; exact P_fail (by decide) _
  by_cases h3 : reserved + amount < reserved ∨ expected + 1 ≤ expected
  · simp [Foundra.SpendQuota.reserve, h1, h2, h3]; exact P_fail (by decide) _
  by_cases h4 : budget < reserved + amount
  · simp [Foundra.SpendQuota.reserve, h1, h2, h3, h4]; exact P_fail (by decide) _
  · simp [Foundra.SpendQuota.reserve, h1, h2, h3, h4]; exact P_pure _ _

private theorem P_initializeQuota (quota authority : AccountView) (budget perRequest : UInt64)
    (s : SvmState) : P (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) s := by
  unfold Foundra.SpendQuota.initializeQuota
  refine P_bind (P_requireSigner _ (by decide) _) fun _ _ =>
    P_bind (P_rawLoadU64 _ _) fun _ _ =>
    P_bind (P_require _ (by decide) _) fun _ _ =>
    P_bind (P_require _ (by decide) _) fun _ _ =>
    P_bind (P_pubkeyCopy _ _ _) fun _ _ =>
    P_bind (P_rawStoreU64 _ _ _) fun _ _ =>
    P_bind (P_rawStoreU64 _ _ _) fun _ _ =>
    P_bind (P_rawStoreU64 _ _ _) fun _ _ =>
    P_bind (P_rawStoreU64 _ _ _) fun _ _ =>
    P_rawStoreU64 _ _ _

private theorem P_reserveQuota (quota authority : AccountView) (sequence amount : UInt64)
    (s : SvmState) : P (Foundra.SpendQuota.reserveQuota quota authority sequence amount) s := by
  unfold Foundra.SpendQuota.reserveQuota
  refine P_bind (P_rawLoadU64 _ _) fun _ _ =>
    P_bind (P_require _ (by decide) _) fun _ _ =>
    P_bind (P_requireKeyEq _ _ (by decide) _) fun _ _ =>
    P_bind (P_rawLoadU64 _ _) fun _ _ =>
    P_bind (P_rawLoadU64 _ _) fun _ _ =>
    P_bind (P_rawLoadU64 _ _) fun _ _ =>
    P_bind (P_rawLoadU64 _ _) fun _ _ =>
    P_bind (P_reserve _ _ _ _ _ _ _) fun _ _ =>
    P_bind (P_rawStoreU64 _ _ _) fun _ _ =>
    P_rawStoreU64 _ _ _

private theorem P_parse2 (input : Ptr) (s : SvmState) : P (Input.parse2 input) s := by
  unfold Input.parse2 Input.numAccounts
  refine P_bind (P_rawLoadU64 _ _) fun _ _ =>
    P_bind (P_require _ (by decide) _) fun _ _ =>
    P_bind (P_nextCursor _ _) fun _ _ =>
    P_bind (P_nextCursor _ _) fun _ _ =>
    P_bind (P_skipAccounts _ _ _) fun _ _ =>
    P_bind (P_rawLoadU64 _ _) fun _ _ =>
    P_pure _ _

private theorem P_entrypoint (input : Ptr) (s : SvmState) :
    P (Foundra.SpendQuota.entrypoint input) s := by
  unfold Foundra.SpendQuota.entrypoint Input.numAccounts
  refine P_bind (P_rawLoadU64 _ _) fun _ _ =>
    P_bind (P_require _ (by decide) _) fun _ _ =>
    P_bind (P_parse2 _ _) fun a _ => ?_
  obtain ⟨quota, authority, ix, programId⟩ := a
  refine P_bind (P_require _ (by decide) _) fun _ _ =>
    P_bind (P_requireNonDup _ (by decide) _) fun _ _ =>
    P_bind (P_requireNonDup _ (by decide) _) fun _ _ =>
    P_bind (P_requireWritable _ (by decide) _) fun _ _ =>
    P_bind (P_requireSigner _ (by decide) _) fun _ _ =>
    P_bind (P_requireKeyEq _ _ (by decide) _) fun _ _ =>
    P_bind (P_rawLoadU64 _ _) fun _ _ =>
    P_bind (P_require _ (by decide) _) fun _ _ =>
    P_bind (P_rawLoadU64 _ _) fun operation _ =>
    P_bind (P_rawLoadU64 _ _) fun first _ =>
    P_bind (P_rawLoadU64 _ _) fun second _ => ?_
  split
  · exact P_initializeQuota _ _ _ _ _
  split
  · exact P_reserveQuota _ _ _ _ _
  · exact P_fail (by decide) _

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  -- convert runEntry success to ok, using err codes are nonzero
  have hok : entrypoint input state = .ok () result := by
    cases h : entrypoint input state with
    | ok u s' =>
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      cases accepted
      cases u
      rfl
    | err code s' =>
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      cases accepted
      rcases P_entrypoint input state with ⟨a, s1, h1⟩ | ⟨c, s1, h1, hc⟩
      · rw [h] at h1; cases h1
      · rw [h] at h1; cases h1; exact absurd rfl hc
  -- extract bind chain
  unfold Foundra.SpendQuota.entrypoint at hok
  rw [bind_ok_iff] at hok
  obtain ⟨count, s1, hcount, hok⟩ := hok
  unfold Input.numAccounts at hcount
  rw [rawLoadU64_ok_iff] at hcount
  obtain ⟨hcount_eq, hs1⟩ := hcount; rw [hs1] at hok; clear hs1; subst hcount_eq
  rw [bind_ok_iff] at hok
  obtain ⟨u, s1, hreq, hok⟩ := hok
  rw [require_ok_iff] at hreq
  obtain ⟨hcount2, hs1⟩ := hreq; rw [hs1] at hok; clear hs1
  have hcount2' : state.readU64 input = 2 := by
    have := beq_iff_eq.mp hcount2; exact this
  rw [bind_ok_iff] at hok
  obtain ⟨⟨quota, authority2, ix, programId⟩, s1, hparse, hok⟩ := hok
  -- parse2 extraction
  unfold Input.parse2 Input.numAccounts at hparse
  rw [bind_ok_iff] at hparse
  obtain ⟨n, s2, hn, hparse⟩ := hparse
  rw [rawLoadU64_ok_iff] at hn
  obtain ⟨hn_eq, hs2⟩ := hn; rw [hs2] at hparse; clear hs2; subst hn_eq
  rw [bind_ok_iff] at hparse
  obtain ⟨u, s2, hreq, hparse⟩ := hparse
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs2⟩ := hreq; rw [hs2] at hparse; clear hs2
  rw [bind_ok_iff] at hparse
  obtain ⟨acc1, s2, hacc1, hparse⟩ := hparse
  rw [second] at hacc1
  cases hacc1
  rw [bind_ok_iff] at hparse
  obtain ⟨after1, s2, hafter1, hparse⟩ := hparse
  obtain ⟨after1', hafter1'⟩ := nextCursor_ok authority state
  rw [hafter1'] at hafter1
  cases hafter1
  rw [bind_ok_iff] at hparse
  obtain ⟨after, s2, hskip, hparse⟩ := hparse
  have hskip' : Input.skipAccounts after1 (state.readU64 input - 2) state = .ok after1 state := by
    rw [hcount2']
    unfold Input.skipAccounts
    simp
  rw [hskip'] at hskip
  cases hskip
  rw [bind_ok_iff] at hparse
  obtain ⟨ixLen, s2, hixLen, hparse⟩ := hparse
  rw [rawLoadU64_ok_iff] at hixLen
  obtain ⟨-, hs2⟩ := hixLen; rw [hs2] at hparse; clear hs2
  -- hparse : pure tuple = ok tuple state
  simp only [Pure.pure, SolanaM.pure, SvmStep.ok.injEq, Prod.mk.injEq] at hparse
  obtain ⟨⟨hquota, hauthority2, -, -⟩, hs1⟩ := hparse
  subst hquota
  subst hauthority2
  rw [← hs1] at hok; clear hs1
  dsimp only at hok
  -- require ix.len
  rw [bind_ok_iff] at hok; obtain ⟨u, s1, hstep, hok⟩ := hok
  rw [require_ok_iff] at hstep; obtain ⟨-, hs1⟩ := hstep; rw [hs1] at hok; clear hs1
  -- requireNonDup quota
  rw [bind_ok_iff] at hok; obtain ⟨u, s1, hstep, hok⟩ := hok
  rw [AccountView.requireNonDup_ok_iff] at hstep; obtain ⟨-, hs1⟩ := hstep; rw [hs1] at hok; clear hs1
  -- requireNonDup authority
  rw [bind_ok_iff] at hok; obtain ⟨u, s1, hstep, hok⟩ := hok
  rw [AccountView.requireNonDup_ok_iff] at hstep; obtain ⟨-, hs1⟩ := hstep; rw [hs1] at hok; clear hs1
  -- requireWritable quota
  rw [bind_ok_iff] at hok; obtain ⟨u, s1, hstep, hok⟩ := hok
  have hw := (requireWritable_ok_iff _ _ state s1).mp hstep
  rw [hw.2] at hok
  -- requireSigner authority: goal 1
  rw [bind_ok_iff] at hok; obtain ⟨u, s1, hstep, hok⟩ := hok
  have hsigner := (requireSigner_ok_iff authority _ state s1).mp hstep
  rw [hsigner.2] at hok
  -- requireKeyEq owner
  rw [bind_ok_iff] at hok; obtain ⟨u, s1, hstep, hok⟩ := hok
  have howner := (requireKeyEq_ok_iff _ _ _ state s1).mp hstep
  rw [howner.2] at hok
  -- dataLen
  rw [bind_ok_iff] at hok; obtain ⟨size, s1, hstep, hok⟩ := hok
  unfold AccountView.dataLen at hstep
  rw [rawLoadU64_ok_iff] at hstep; obtain ⟨hsize_eq, hs1⟩ := hstep; rw [hs1] at hok; clear hs1; subst hsize_eq
  -- require size
  rw [bind_ok_iff] at hok; obtain ⟨u, s1, hstep, hok⟩ := hok
  rw [require_ok_iff] at hstep; obtain ⟨-, hs1⟩ := hstep; rw [hs1] at hok; clear hs1
  -- load operation / first / second
  rw [bind_ok_iff] at hok; obtain ⟨operation, s1, hstep, hok⟩ := hok
  unfold loadU64 at hstep
  rw [rawLoadU64_ok_iff] at hstep; obtain ⟨-, hs1⟩ := hstep; rw [hs1] at hok; clear hs1
  rw [bind_ok_iff] at hok; obtain ⟨first, s1, hstep, hok⟩ := hok
  unfold loadU64 at hstep
  rw [rawLoadU64_ok_iff] at hstep; obtain ⟨-, hs1⟩ := hstep; rw [hs1] at hok; clear hs1
  rw [bind_ok_iff] at hok; obtain ⟨secondVal, s1, hstep, hok⟩ := hok
  unfold loadU64 at hstep
  rw [rawLoadU64_ok_iff] at hstep; obtain ⟨-, hs1⟩ := hstep; rw [hs1] at hok; clear hs1
  by_cases hop1 : operation = 1
  · rw [ite_eq_left (by simp [hop1])] at hok
    have hrej := Foundra.SpendQuota.initializeQuotaRejectsInitialized
      (Input.firstAccount input) authority first secondVal state
      (by rw [initialized]; decide)
    simp only [SolanaM.runEntry, hok] at hrej
    exact absurd rfl hrej.1
  by_cases hop2 : operation = 2
  · rw [ite_eq_right (by simp [hop1]), ite_eq_left (by simp [hop2])] at hok
    unfold Foundra.SpendQuota.reserveQuota at hok
    rw [bind_ok_iff] at hok; obtain ⟨version, s1, hstep, hok⟩ := hok
    unfold AccountView.readDataU64 at hstep
    rw [rawLoadU64_ok_iff] at hstep; obtain ⟨-, hs1⟩ := hstep; rw [hs1] at hok; clear hs1
    rw [bind_ok_iff] at hok; obtain ⟨u, s1, hstep, hok⟩ := hok
    rw [require_ok_iff] at hstep; obtain ⟨-, hs1⟩ := hstep; rw [hs1] at hok; clear hs1
    rw [bind_ok_iff] at hok; obtain ⟨u, s1, hstep, hok⟩ := hok
    have hkey := (requireKeyEq_ok_iff _ _ _ state s1).mp hstep
    exact ⟨hsigner.1, hkey.1⟩
  · rw [ite_eq_right (by simp [hop1]), ite_eq_right (by simp [hop2])] at hok
    simp [SolanaM.fail] at hok
