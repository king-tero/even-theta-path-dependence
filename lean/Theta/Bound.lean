import Theta.Project

/-! Internally disjoint paths of even length in the copied graph. -/

set_option autoImplicit false
set_option warningAsError true

namespace Theta
open scoped Classical

variable {X Y : Type} {k r B : ℕ} {A : X → Y → Prop}

def disjointXs {Z : Type} (s : Finset ℕ) (xs : ℕ → List Z) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ xs i, x ∉ xs j

/-- The last X entry is the terminal, so it is omitted from the internal vertices. -/
def fromX (A : X → Y → Prop) (k B : ℕ) : Prop :=
  ∀ (x b : X), x ≠ b → ∀ (s : Finset ℕ) (p : ℕ → List (Y × X)),
    separated s p → disjointXs s (fun i => ((p i).map Prod.snd).dropLast) →
    (∀ i ∈ s, (p i).length = k ∧ path A x (p i) b) → s.card ≤ B

/-- Both endpoint edges are included separately, so all X entries are internal. -/
def fromY (A : X → Y → Prop) (k B : ℕ) : Prop :=
  ∀ (v w : Y), v ≠ w → ∀ (s : Finset ℕ) (a b : ℕ → X) (p : ℕ → List (Y × X)),
    separated s p → disjointXs s (fun i => a i :: (p i).map Prod.snd) →
    (∀ i ∈ s, A (a i) v ∧ A (b i) w ∧
      v ∉ (p i).map Prod.fst ∧ w ∉ (p i).map Prod.fst ∧
      (p i).length + 1 = k ∧ path A (a i) (p i) (b i)) → s.card ≤ B

lemma head_internal (x : X) (p : List (Y × X)) (h : 2 ≤ p.length) :
    (p.map Prod.snd).headD x ∈ (p.map Prod.snd).dropLast := by
  match p with
  | [] => simp at h
  | [_] => simp at h
  | _ :: _ :: _ => simp

lemma separated_subfamily {s t : Finset ℕ} {Z : Type}
    {p : ℕ → List (Y × Z)} {q : ℕ → List (Y × X)}
    (hp : separated s p) (ht : t ⊆ s)
    (hq : ∀ i ∈ s, (q i).map Prod.fst ⊆ (p i).map Prod.fst) : separated t q := by
  intro i hi j hj hn y hy hz
  exact hp i (ht hi) j (ht hj) hn y (hq i (ht hi) hy) (hq j (ht hj) hz)

theorem copy_X (hk : 2 ≤ k) (hg : girthGT A k) (hc : capX A k B) :
    fromX (clone r A) k (B + r) := by
  intro x b _ s p sep dis hp
  let q := fun i => core x (p i)
  let f := fun i => ((p i).map Prod.snd).headD x
  have hq (i : ℕ) (hi : i ∈ s) :=
    core_spec hg (hp i hi).2.1 (hp i hi).2.2.1 (hp i hi).1.le
  have hmem (i : ℕ) (hi : i ∈ s) : f i ∈ ((p i).map Prod.snd).dropLast :=
    head_internal x (p i) (hk.trans (hp i hi).1.ge)
  refine split_count s f (fun i => q i ≠ []) ?_ ?_ ?_
  · intro i hi j hj he
    by_contra hn
    exact dis i hi j hj hn (f i) (hmem i hi) (he.symm ▸ hmem j hj)
  · by_cases hb : x.1 = b.1
    · have ht : s.filter (fun i => q i ≠ []) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨his,hne⟩ := Finset.mem_filter.mp hi
        exact path_ne (hq i his).1 hne hb
      rw [ht]
      exact Nat.zero_le _
    · apply hc x.1 b.1 hb _ q
      · exact separated_subfamily sep (Finset.filter_subset _ _)
          (fun i hi => (hq i hi).2.2.1)
      · intro i hi
        obtain ⟨his,hne⟩ := Finset.mem_filter.mp hi
        exact ⟨hne,(hq i his).2.1.trans (hp i his).1.le,(hq i his).1⟩
  · intro i hi hne j hj hne'
    have h := ((hq i hi).2.2.2 (not_not.mp hne)).2
    exact h.trans ((hq j hj).2.2.2 (not_not.mp hne')).2.symm

theorem copy_Y (hk : 2 ≤ k) (hg : girthGT A k) (hc : capY A k B) :
    fromY (clone r A) k (B + r) := by
  intro v w hvw s a b p sep dis hp
  let q := fun i => core (a i) (p i)
  have hq (i : ℕ) (hi : i ∈ s) :=
    core_spec hg (hp i hi).2.2.2.2.2.1 (hp i hi).2.2.2.2.2.2.1
      (show (p i).length ≤ k from (Nat.le_succ _).trans (hp i hi).2.2.2.2.1.le)
  have hboth (i : ℕ) (hi : i ∈ s) (he : q i = []) : A (a i).1 w := by
    rw [((hq i hi).2.2.2 he).1]
    exact (hp i hi).2.1
  refine split_count s a (fun i => q i ≠ []) ?_ ?_ ?_
  · intro i hi j hj h
    by_contra hn
    exact dis i hi j hj hn (a i) (by simp) (by simp [h])
  · apply hc v w hvw _ (fun i => (a i).1) (fun i => (b i).1) q
    · exact separated_subfamily sep (Finset.filter_subset _ _)
        (fun i hi => (hq i hi).2.2.1)
    · intro i hi
      obtain ⟨his,hne⟩ := Finset.mem_filter.mp hi
      obtain ⟨h1,h2,h3,h4,h5,_⟩ := hp i his
      have hsub := (hq i his).2.2.1
      exact ⟨h1,h2,fun h => h3 (hsub h),fun h => h4 (hsub h),hne,
        (Nat.succ_le_succ (hq i his).2.1).trans h5.le,(hq i his).1⟩
  · intro i hi he j hj he'
    exact common_unique hg hk hvw (hp i hi).1 (hboth i hi (not_not.mp he))
      (hp j hj).1 (hboth j hj (not_not.mp he'))

theorem copy_bound (hk : 2 ≤ k) (hg : girthGT A k) (hx : capX A k B) (hy : capY A k B) :
    fromX (clone r A) k (B + r) ∧ fromY (clone r A) k (B + r) :=
  ⟨copy_X hk hg hx, copy_Y hk hg hy⟩

end Theta

