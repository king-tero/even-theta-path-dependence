import Theta.Walk

/-! Projection from copies of X to the original bipartite graph. -/

set_option autoImplicit false
set_option warningAsError true

namespace Theta
open scoped Classical

variable {X Y : Type} {k r B : ℕ}

def clone (r : ℕ) (A : X → Y → Prop) (x : X × Fin r) (y : Y) : Prop := A x.1 y

def separated {Z : Type} (s : Finset ℕ) (p : ℕ → List (Y × Z)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ y ∈ (p i).map Prod.fst, y ∉ (p j).map Prod.fst

/-- Bound on positive paths with endpoints in X. Each step contains an internal Y. -/
def capX (A : X → Y → Prop) (k B : ℕ) : Prop :=
  ∀ (x b : X), x ≠ b → ∀ (s : Finset ℕ) (p : ℕ → List (Y × X)),
    separated s p →
    (∀ i ∈ s, p i ≠ [] ∧ (p i).length ≤ k ∧ path A x (p i) b) → s.card ≤ B

/-- Bound on paths from v to w formed by adjoining the two endpoint edges.
The intervening X-to-X path must contain an internal Y. -/
def capY (A : X → Y → Prop) (k B : ℕ) : Prop :=
  ∀ (v w : Y), v ≠ w → ∀ (s : Finset ℕ) (a b : ℕ → X) (p : ℕ → List (Y × X)),
    separated s p →
    (∀ i ∈ s, A (a i) v ∧ A (b i) w ∧
      v ∉ (p i).map Prod.fst ∧ w ∉ (p i).map Prod.fst ∧
      p i ≠ [] ∧ (p i).length + 1 ≤ k ∧ path A (a i) (p i) (b i)) → s.card ≤ B

def project (p : List (Y × X × Fin r)) : List (Y × X) := p.map fun e => (e.1, e.2.1)

noncomputable def core (x : X × Fin r) (p : List (Y × X × Fin r)) :
    List (Y × X) := reduce x.1 (project p)

variable {A : X → Y → Prop} {x b : X × Fin r} {p : List (Y × X × Fin r)}

lemma project_walk (h : walk (clone r A) x p b) : walk A x.1 (project p) b.1 := by
  induction p generalizing x with
  | nil =>
    exact congrArg Prod.fst (show x = b from h)
  | cons e tail ih =>
    obtain ⟨y,a⟩ := e
    obtain ⟨hxy,hay,ht⟩ :=
      (show clone r A x y ∧ clone r A a y ∧ walk (clone r A) a tail b from h)
    exact ⟨hxy,hay,ih ht⟩

lemma project_labels (p : List (Y × X × Fin r)) :
    (project p).map Prod.fst = p.map Prod.fst := by
  simp [project, Function.comp_def]

theorem core_spec (hg : girthGT A k) (hw : walk (clone r A) x p b)
    (hn : (p.map Prod.fst).Nodup) (hl : p.length ≤ k) :
    path A x.1 (core x p) b.1 ∧ (core x p).length ≤ p.length ∧
    (core x p).map Prod.fst ⊆ p.map Prod.fst ∧
    (core x p = [] → x.1 = b.1 ∧ ((p.map Prod.snd).headD x).1 = x.1) := by
  obtain ⟨hs,hp,ha⟩ := reduce_spec hg (project_walk hw)
    ((project_labels p).symm ▸ hn) (by simpa [project] using hl)
  refine ⟨hp, ?_, ?_, ?_⟩
  · exact hs.length_le.trans (by simp [project])
  · rw [← project_labels p]
    exact (hs.map Prod.fst).subset
  · intro h
    refine ⟨?_,?_⟩
    · have hx : walk A x.1 (core x p) b.1 := hp.1
      rw [h] at hx
      exact hx
    · specialize ha h
      cases p with
      | nil => rfl
      | cons e tail =>
        exact ha e.2.1 (by simp [project])

theorem split_count (s : Finset ℕ) (f : ℕ → X × Fin r) (p : ℕ → Prop) [DecidablePred p]
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j)
    (hgood : (s.filter p).card ≤ B)
    (hbad : ∀ i ∈ s, ¬p i → ∀ j ∈ s, ¬p j → (f i).1 = (f j).1) :
    s.card ≤ B + r := by
  have left : (s.filter fun i => ¬ p i).card ≤ r := by
    rw [← Fintype.card_fin r, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun i => (f i).2) (by simp [Set.MapsTo])
    intro i hi j hj h
    obtain ⟨hi,hpi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hpj⟩ := Finset.mem_filter.mp hj
    exact hinj i hi j hj (Prod.ext (hbad i hi hpi j hj hpj) h)
  rw [← Finset.card_filter_add_card_filter_not (s := s) p]
  exact Nat.add_le_add hgood left

end Theta

