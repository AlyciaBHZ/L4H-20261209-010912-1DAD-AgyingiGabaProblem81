import Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set
universe u
variable {X : Type u} [PartialOrder X] (Q : AgyingiGabaProblem81.Space X)

/- Adapted from the-omega-institute/trureturing D5/S3/Topology/QuasiMetric/AgyingiGaba83.lean
   dec74e234944d08d916c2a4fcfe737c8fc775e76 (Apache-2.0).
   Modified for sequences and globally bounded spaces. -/
namespace AgyingiGabaProblem81.Space
universe w
theorem diag (x : X) : Q.d x x = 0 := (Q.zero_iff x x).2 le_rfl
theorem balls {J : Type w} (c : J → X) (r t : J → ℝ)
    (hr : ∀ j, 0 ≤ r j) (ht : ∀ j, 0 ≤ t j)
    (h : ∀ i j, Q.d (c i) (c j) ≤ r i + t j) :
    ∃ z, ∀ j, Q.d (c j) z ≤ r j ∧ Q.d z (c j) ≤ t j := by
  obtain ⟨z, hz⟩ := Q.hyperconvex (range fun j => (c j, r j, t j))
    (by rintro _ ⟨j, rfl⟩; exact ⟨hr j, ht j⟩)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  exact ⟨z, fun j => hz _ ⟨j, rfl⟩⟩

/-- Finite copowers (Agyingi–Gaba, Proposition 3.3). -/
theorem exists_copower (s : X) (r : ℝ) (hr : 0 ≤ r) :
    ∃ z, Q.d s z ≤ r ∧ ∀ y, Q.d z y = max (Q.d s y - r) 0 := by
  obtain ⟨z, hz⟩ := Q.balls id (fun y => Q.d y s + r) (fun y => max (Q.d s y - r) 0)
    (fun y => add_nonneg (Q.nonneg _ _) hr) (fun _ => le_max_right _ _)
    (fun x y => by
      have := le_max_left (Q.d s y - r) 0
      have := Q.triangle x s y
      show Q.d x y ≤ Q.d x s + r + max (Q.d s y - r) 0
      linarith)
  have hsz : Q.d s z ≤ r := by simpa [Q.diag] using (hz s).1
  exact ⟨z, hsz, fun y => le_antisymm (hz y).2 (max_le (by
    have := Q.triangle s z y
    linarith) (Q.nonneg _ _))⟩

def Regular : Prop := ∀ x : ℕ → X, Monotone x → ∃ s, Q.SymmConverges x s
theorem seq_smyth (h : Q.Regular) : Q.SmythComplete := by
  intro x hx
  let e (n : ℕ) : ℝ := (1 / 2) ^ n
  have ep (n) : 0 < e n := by dsimp [e]; positivity
  have es (n) : e (n + 1) = e n / 2 := by rw [show e (n + 1) = e n * (1 / 2) from pow_succ _ _]; ring
  have eb (n) : e n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  choose cut hcut using fun n => hx (e n) (ep n)
  let k : ℕ → ℕ := Nat.rec (cut 0) (fun n a => max (cut (n + 1)) (a + 1))
  have hk (n) : cut n ≤ k n := by cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have km : Monotone k := monotone_nat_of_le_succ fun n =>
    (Nat.le_succ _).trans (le_max_right _ _)
  have ki (n) : n ≤ k n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (le_max_right _ _)
  choose q hq hform using fun n => Q.exists_copower (x (k n)) (2 * e n) (by positivity)
  have hforward (n) : Q.d (q n) (x (k n)) = 0 := by
    rw [hform, Q.diag, max_eq_right (by linarith [ep n])]
  have hmono : Monotone q := monotone_nat_of_le_succ fun n => by
    apply (Q.zero_iff _ _).1
    rw [hform, max_eq_right]
    linarith [hcut n _ (hk n) _ (km (Nat.le_succ n)), Q.triangle (x (k n)) (x (k (n+1))) (q (n+1)), hq (n+1), es n]
  obtain ⟨s, hs⟩ := h q hmono
  refine ⟨s, ?_⟩
  intro ε hε
  obtain ⟨a, ha⟩ := hs (ε / 4) (by positivity)
  obtain ⟨b, hb₀⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have anti : Antitone e := antitone_nat_of_succ_le fun n => by
    rw [es]; linarith [ep n]
  have hb (m) (hm : b ≤ m) : e m < ε / 4 := (anti hm).trans_lt hb₀
  let n := max a b
  have close (m) (hm : n ≤ m) :
      Q.d (x (k m)) s < 3 * ε / 4 ∧ Q.d s (x (k m)) < ε / 4 := by
    obtain ⟨h₁, h₂⟩ := ha m ((le_max_left _ _).trans hm)
    have he := hb m ((le_max_right _ _).trans hm)
    constructor
    · linarith [Q.triangle (x (k m)) (q m) s, hq m]
    · linarith [Q.triangle s (q m) (x (k m)), hforward m]
  refine ⟨k n, fun j hj => ?_⟩
  have hn := close n le_rfl
  have hj' := close j ((ki n).trans hj)
  have hem := hb n (le_max_right _ _)
  have h₁ := hcut n (k n) (hk n) j hj
  have h₂ := hcut n j ((hk n).trans hj) (k j) (ki j)
  constructor
  · linarith [Q.triangle (x j) (x (k j)) s]
  · linarith [Q.triangle s (x (k n)) (x j)]


theorem weighted (B : Q.Bounded) {I : Type w} (f : I → X) (r : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    ∃ z, (∀ i, Q.d (f i) z ≤ r i) ∧
      ∀ y t, 0 ≤ t → (∀ i, Q.d (f i) y ≤ r i + t) → Q.d z y ≤ t := by
  obtain ⟨M,hM⟩ := B
  obtain ⟨a,_⟩ := Q.hyperconvex ∅ (by simp) (by simp)
  have hm := (Q.nonneg a a).trans (hM a a)
  let U := {p : X × ℝ // 0 ≤ p.2 ∧ ∀ i, Q.d (f i) p.1 ≤ r i + p.2}
  obtain ⟨z,hz⟩ := Q.balls (J := I ⊕ U) (Sum.elim f fun p => p.val.1)
    (Sum.elim r fun _ => M) (Sum.elim (fun _ => M) fun p => p.val.2)
    (by rintro (i|p); exact hr i; exact hm)
    (by rintro (i|p); exact hm; exact p.property.1)
    (by
      rintro (i|p) (j|q)
      · exact (hM _ _).trans (le_add_of_nonneg_left (hr i))
      · exact q.property.2 i
      · exact (hM _ _).trans (le_add_of_nonneg_left hm)
      · exact (hM _ _).trans (le_add_of_nonneg_right q.property.1))
  exact ⟨z,fun i => (hz (.inl i)).1,fun y t ht h => (hz (.inr ⟨(y,t),ht,h⟩)).2⟩

theorem below {x y : X} (h : Q.d x y ≤ 0) : x ≤ y :=
  (Q.zero_iff _ _).mp (le_antisymm h (Q.nonneg _ _))

theorem dm {a b : X} (h : a ≤ b) (y : X) : Q.d a y ≤ Q.d b y := by
  simpa [(Q.zero_iff _ _).mpr h] using Q.triangle a b y

theorem dr (x : X) {a b : X} (h : a ≤ b) : Q.d x b ≤ Q.d x a := by
  simpa [(Q.zero_iff _ _).mpr h] using Q.triangle x a b

theorem supseq (B : Q.Bounded) (f : ℕ → X) :
    ∃ z, (∀ i, f i ≤ z) ∧ ∀ y t, (∀ i, Q.d (f i) y ≤ t) → Q.d z y ≤ t := by
  obtain ⟨z,h,k⟩ := Q.weighted B f (fun _ => 0) (fun _ => le_rfl)
  exact ⟨z,fun i => Q.below (h i),fun y t ht => k y t ((Q.nonneg _ _).trans (ht 0))
    fun i => by simpa using ht i⟩



theorem realize (B : Q.Bounded) (b : X) (hb : ∀ y, b ≤ y)
    (c : ℕ → X) (mc : Monotone c) (z : X) (e : ℝ) (he : 0 < e)
    (norm : ∀ i, Q.d (c i) b ≤ Q.d (c 0) b)
    (shift : ∀ i j, Q.d (c (i+1)) (c (j+1)) ≤ Q.d (c i) (c j))
    (gap : ∀ i, e ≤ Q.d (c (i+1)) (c i))
    (zb : Q.d z b ≤ e/2 + Q.d (c 0) b)
    (zc : Q.d z (c 0) ≤ e)
    (away : ∀ y, (∀ w t, (∀ i, Q.d (c i) w ≤ t) → Q.d y w ≤ t) → e/2 < Q.d z y) :
    ∃ (a : X) (T : X → X) (s : X), (∀ x, a ≤ x) ∧ Q.Nonexpansive T ∧
      IsLUB (range fun n : ℕ => T^[n] a) s ∧
      ¬ Q.OrderCauchy (fun n : ℕ => T^[n] a) ∧ T s ≠ s := by
  obtain ⟨s,hs,ks⟩ := Q.supseq B c
  have least (y : X) (hy : ∀ i, c i ≤ y) : s ≤ y :=
    Q.below (ks y 0 fun i => ((Q.zero_iff _ _).mpr (hy i)).le)
  let f : Option (Option ℕ) → X
    | none => c 0
    | some none => z
    | some (some i) => c (i+1)
  let r (x : X) : Option (Option ℕ) → ℝ
    | none => 0
    | some none => e/2 + Q.d s x
    | some (some i) => Q.d (c i) x
  have hr (x : X) : ∀ i, 0 ≤ r x i := by
    rintro (_|(_|i))
    · exact le_rfl
    · exact add_nonneg (by positivity) (Q.nonneg _ _)
    · exact Q.nonneg _ _
  choose T lo hi using fun x => Q.weighted B f (r x) (hr x)
  have ne : Q.Nonexpansive T := by
    intro x y
    apply hi x _ _ (Q.nonneg _ _)
    intro i
    apply (lo y i).trans
    rcases i with _|(_|i)
    · exact le_add_of_nonneg_right (Q.nonneg _ _)
    · change e/2 + Q.d s y ≤ e/2 + Q.d s x + Q.d x y
      linarith [Q.triangle s x y]
    · exact Q.triangle _ _ _
  have start : T b = c 0 := by
    refine le_antisymm (Q.below (hi b _ _ le_rfl ?_)) (Q.below (lo b none))
    rintro (_|(_|i)) <;> rw [add_zero]
    · exact (Q.diag _).le
    · change Q.d z (c 0) ≤ e/2 + Q.d s b
      linarith [Q.dr z (hb (c 0)), Q.dm (hs 0) b]
    · exact (Q.dr _ (hb _)).trans ((norm _).trans (Q.dm (mc (Nat.zero_le i)) b))
  have step (j : ℕ) : T (c j) = c (j+1) := by
    have low : Q.d (c (j+1)) (T (c j)) ≤ Q.d (c j) (c j) := lo _ (some (some j))
    refine le_antisymm (Q.below (hi _ _ _ le_rfl ?_)) (Q.below (low.trans_eq (Q.diag _)))
    rintro (_|(_|i)) <;> rw [add_zero]
    · exact ((Q.zero_iff _ _).mpr (mc (Nat.zero_le _))).le
    · change Q.d z (c (j+1)) ≤ e/2 + Q.d s (c j)
      linarith [Q.dr z (mc (Nat.zero_le (j+1))), gap j, Q.dm (hs (j+1)) (c j)]
    · exact shift i j
  have it (n : ℕ) : T^[n+1] b = c n := by
    induction n with
    | zero => exact start
    | succ n ih => rw [Function.iterate_succ_apply', ih, step]
  refine ⟨b,T,s,hb,ne,⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨(_|n),rfl⟩
    · exact hb _
    · exact (it n).le.trans (hs n)
  · intro y hy
    apply least
    intro i
    rw [← it]
    exact hy (mem_range_self _)
  · intro h
    obtain ⟨n,hn⟩ := h e he
    have bad := hn (n+1) (Nat.le_succ _) (n+2) (Nat.le_succ _)
    dsimp only at bad
    rw [it (n+1), it n] at bad
    exact (gap n).not_gt bad
  · intro eq
    have h : Q.d z (T s) ≤ e/2 + Q.d s s := lo s (some none)
    rw [eq, Q.diag, add_zero] at h
    exact (away s ks).not_ge h



theorem build (B : Q.Bounded) (b : X) (hb : ∀ y, b ≤ y)
    (a : ℕ → X) (ma : Monotone a) (s : X) (hs : ∀ i, a i ≤ s)
    (ks : ∀ y t, (∀ i, Q.d (a i) y ≤ t) → Q.d s y ≤ t)
    (e : ℝ) (he : 0 < e) (far : ∀ i, 4*e ≤ Q.d s (a i)) :
    ∃ (p : X) (T : X → X) (v : X), (∀ x, p ≤ x) ∧ Q.Nonexpansive T ∧
      IsLUB (range fun n : ℕ => T^[n] p) v ∧
      ¬ Q.OrderCauchy (fun n : ℕ => T^[n] p) ∧ T v ≠ v := by
  have approx (y : X) (t : ℝ) (ht : t < Q.d s y) : ∃ i, t < Q.d (a i) y := by
    by_contra! h
    exact ht.not_ge (ks _ _ h)
  obtain ⟨k,hk⟩ := approx b (Q.d s b - e/2) (by linarith)
  obtain ⟨l,hl⟩ := approx (a k) (Q.d s (a k) - e/2) (by linarith)
  let r (n : ℕ) := e + e * (1/2 : ℝ)^n
  have rp (n) : e < r n := by dsimp [r]; exact lt_add_of_pos_right _ (by positivity)
  have rd (n) : r (n+1) < r n := by
    dsimp [r]
    rw [pow_succ]
    linarith [show 0 < e * (1/2 : ℝ)^n by positivity]
  have ru (n) : r n ≤ 2*e := by
    have h := (antitone_nat_of_succ_le (f := r) fun i => (rd i).le) (Nat.zero_le n)
    simpa [r,two_mul] using h
  have make (n i : ℕ) : ∃ x, a k ≤ x ∧ Q.d (a i) x ≤ e ∧ Q.d s x ≤ e + r n ∧
      ∀ y t, 0 ≤ t → Q.d (a k) y ≤ t → Q.d (a i) y ≤ e+t →
        Q.d s y ≤ e + r n + t → Q.d x y ≤ t := by
    let f : Option Bool → X | none => a k | some true => a i | some false => s
    let g : Option Bool → ℝ | none => 0 | some true => e | some false => e+r n
    obtain ⟨x,h,u⟩ := Q.weighted B f g (by
      rintro (_|(_|_))
      · exact le_rfl
      · change 0 ≤ e + r n; linarith [rp n]
      · exact he.le)
    refine ⟨x,Q.below (h none),h (some true),h (some false),?_⟩
    intro y t ht h₁ h₂ h₃
    apply u _ _ ht
    rintro (_|(_|_))
    · exact h₁.trans (le_add_of_nonneg_left le_rfl)
    · exact h₃
    · exact h₂
  choose x anchor hit cap upper using make
  have tight (n i) : e + r n ≤ Q.d s (x n i) := by
    let j := max i k
    have big : e + r n ≤ Q.d s (a j) := by linarith [far j, ru n]
    have h := upper n i (a j) (Q.d s (a j) - (e+r n)) (by linarith)
      (by rw [(Q.zero_iff _ _).mpr (ma (le_max_right i k))]; linarith)
      (by rw [(Q.zero_iff _ _).mpr (ma (le_max_left i k))]; linarith) (by linarith)
    linarith [Q.triangle s (x n i) (a j)]
  choose next hn using fun n i => approx (x n i) (e+r (n+1)) ((add_lt_add_right (rd n) e).trans_le (tight n i))
  let j : ℕ → ℕ := Nat.rec l fun n i => max i (next n i)
  let c (n : ℕ) := x n (j n)
  have mc : Monotone c := monotone_nat_of_le_succ fun n => by
    apply Q.below
    apply upper _ _ _ _ le_rfl
    · exact ((Q.zero_iff _ _).mpr (anchor _ _)).le
    · rw [add_zero]
      exact (Q.dm (ma (le_max_left (j n) (next n (j n)))) _).trans (hit _ _)
    · rw [add_zero]
      exact (cap (n+1) _).trans (by linarith [rd n])
  have sep (n) : r (n+1) ≤ Q.d (c (n+1)) (c n) := by
    have h : Q.d (a (next n (j n))) (c (n+1)) ≤ e :=
      (Q.dm (ma (le_max_right (j n) (next n (j n)))) _).trans (hit _ _)
    have hh : e+r (n+1) < Q.d (a (next n (j n))) (c n) := hn n (j n)
    linarith [Q.triangle (a (next n (j n))) (c (n+1)) (c n)]
  refine Q.realize B b hb c mc (a l) e he ?_ ?_ (fun i => (rp _).le.trans (sep i)) ?_ (hit 0 l) ?_
  · intro i
    apply upper _ _ _ _ (Q.nonneg _ _)
    · exact Q.dm (anchor 0 l) b
    · have h : Q.d (a k) b ≤ Q.d (c 0) b := Q.dm (anchor 0 l) b
      linarith [Q.dm (hs (j i)) b]
    · have h : Q.d (a k) b ≤ Q.d (c 0) b := Q.dm (anchor 0 l) b
      linarith [rp i]
  · intro i m
    by_cases h : i ≤ m
    · rw [(Q.zero_iff _ _).mpr (mc (Nat.succ_le_succ h))]
      exact Q.nonneg _ _
    have big := (sep m).trans (Q.dm (mc (Nat.lt_of_not_ge h)) (c m))
    apply upper _ _ _ _ (Q.nonneg _ _)
    · exact (((Q.zero_iff _ _).mpr (anchor _ _)).le.trans (Q.nonneg _ _))
    · have hh : Q.d s (c (m+1)) ≤ e+r (m+1) := cap _ _
      linarith [Q.dm (hs (j (i+1))) (c (m+1))]
    · have hh : Q.d s (c (m+1)) ≤ e+r (m+1) := cap _ _
      linarith [rp (i+1)]
  · have h : Q.d (a k) b ≤ Q.d (c 0) b := Q.dm (anchor 0 l) b
    linarith [Q.dm (hs l) b]
  · intro y hy
    have h := hy (a k) (Q.d s (a k) - e) fun i =>
      upper i (j i) _ _ (by linarith [far k]) (by rw [Q.diag]; linarith [far k])
        (by linarith [Q.dm (hs (j i)) (a k)]) (by linarith [rp i])
    linarith [Q.triangle (a l) y (a k)]



theorem answer :

    Q.Bounded → ¬ Q.SmythComplete →
      ∃ (b : X) (T : X → X) (s : X),
        (∀ x, b ≤ x) ∧ Q.Nonexpansive T ∧
        IsLUB (range fun n : ℕ => T^[n] b) s ∧
        ¬ Q.OrderCauchy (fun n : ℕ => T^[n] b) ∧ T s ≠ s := by
  intro B bad
  obtain ⟨b,_,hb⟩ := Q.weighted B (fun i : Empty => i.elim) (fun _ => 0) (fun _ => le_rfl)
  have bot (y : X) : b ≤ y := Q.below (hb _ _ le_rfl (by rintro ⟨⟩))
  have fail : ¬ Q.Regular := fun h => bad (Q.seq_smyth h)
  unfold Regular at fail
  push Not at fail
  obtain ⟨a,ma,ha⟩ := fail
  obtain ⟨s,hs,ks⟩ := Q.supseq B a
  have no := ha s
  unfold SymmConverges at no
  push Not at no
  obtain ⟨ε,hε,h⟩ := no
  apply Q.build B b bot a ma s hs ks (ε/4) (by positivity)
  intro i
  obtain ⟨j,hj,hj'⟩ := h i
  have z := (Q.zero_iff _ _).mpr (hs j)
  have r := hj' (z.trans_lt hε)
  linarith [Q.dr s (ma hj)]
end AgyingiGabaProblem81.Space
