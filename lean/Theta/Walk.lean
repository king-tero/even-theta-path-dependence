import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
A step (y,z) from x records the two edges x--y--z. The two vertex types
are the two parts, and vertices are tagged by their position in the bipartition.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Theta
variable {X Y : Type} {k : ℕ}

def walk (A : X → Y → Prop) (x : X) (p : List (Y × X)) (b : X) : Prop :=
  match p with
  | [] => x = b
  | (y,z) :: tail => A x y ∧ A z y ∧ walk A z tail b

/-- Cycles of length 2h are lists of h steps with distinct destinations
and distinct intervening vertices. The last destination is the start. -/
def girthGT (A : X → Y → Prop) (k : ℕ) : Prop :=
  ∀ (x : X) (p : List (Y × X)), 2 ≤ p.length → p.length ≤ k →
    walk A x p x → (p.map Prod.fst).Nodup → (p.map Prod.snd).Nodup → False

def path (A : X → Y → Prop) (x : X) (p : List (Y × X)) (b : X) : Prop :=
  walk A x p b ∧ (p.map Prod.fst).Nodup ∧ (x :: p.map Prod.snd).Nodup

variable {A : X → Y → Prop} {x b : X} {p : List (Y × X)}

lemma to_vertex (hw : walk A x p b) {z : X} (hz : z ∈ p.map Prod.snd) :
    ∃ q : List (Y × X), q.Sublist p ∧ 0 < q.length ∧ walk A x q z := by
  induction p generalizing x with
  | nil => simp at hz
  | cons e tail ih =>
    obtain ⟨y,a⟩ := e
    obtain ⟨hxy,hay,ht⟩ := (show A x y ∧ A a y ∧ walk A a tail b from hw)
    simp only [List.map_cons, List.mem_cons] at hz
    rcases hz with h | h
    · refine ⟨[(y,a)], ?_, by simp, ?_⟩
      · exact (List.nil_sublist tail).cons_cons (y,a)
      · exact ⟨hxy,hay,h.symm⟩
    · obtain ⟨q,hq,_,hr⟩ := ih ht h
      exact ⟨(y,a) :: q, hq.cons_cons _, by simp, hxy, hay, hr⟩

lemma no_return {y : Y} {a : X} (hg : girthGT A k) (hxy : A x y) (hay : A a y)
    (hp : path A a p b) (hy : y ∉ p.map Prod.fst) (hlen : p.length < k)
    (hne : x ≠ a) : (x :: a :: p.map Prod.snd).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,hp.2.2⟩
  intro h
  rcases List.mem_cons.mp h with h | h
  · exact hne h
  obtain ⟨q,hs,hq,hw⟩ := to_vertex hp.1 h
  have hl := hs.length_le
  refine hg x ((y,a)::q) ?_ ?_ ⟨hxy,hay,hw⟩ ?_ ?_
  · simp only [List.length_cons]
    omega
  · simp only [List.length_cons]
    omega
  · apply List.nodup_cons.mpr
    exact ⟨fun h => hy ((hs.map Prod.fst).subset h), hp.2.1.sublist (hs.map Prod.fst)⟩
  · exact hp.2.2.sublist ((hs.map Prod.snd).cons_cons a)



/-- Delete exactly the steps which return immediately to their starting vertex. -/
def reduce [DecidableEq X] (x : X) (p : List (Y × X)) : List (Y × X) :=
  match p with
  | [] => []
  | (y,a) :: tail =>
    if x = a then reduce a tail else (y,a) :: reduce a tail

theorem reduce_spec [DecidableEq X] (hg : girthGT A k) (hw : walk A x p b)
    (hn : (p.map Prod.fst).Nodup) (hk : p.length ≤ k) :
    (reduce x p).Sublist p ∧ path A x (reduce x p) b ∧
      (reduce x p = [] → ∀ z ∈ p.map Prod.snd, z = x) := by
  induction p generalizing x with
  | nil =>
    exact ⟨List.Sublist.refl _, ⟨hw, by simp [reduce], by simp [reduce]⟩, by simp⟩
  | cons e tail ih =>
    obtain ⟨y,a⟩ := e
    obtain ⟨hxy,hay,ht⟩ := (show A x y ∧ A a y ∧ walk A a tail b from hw)
    obtain ⟨hy,hn'⟩ := List.nodup_cons.mp hn
    simp only [List.length_cons] at hk
    obtain ⟨hs,hp,hall⟩ := ih ht hn' (by omega)
    simp only [reduce]
    split
    · rename_i he
      subst x
      refine ⟨hs.cons _, hp, ?_⟩
      intro h z hz
      rcases List.mem_cons.mp hz with h' | h'
      · exact h'
      · exact hall h z h'
    · rename_i he
      have hnm : y ∉ (reduce a tail).map Prod.fst := fun h => hy ((hs.map Prod.fst).subset h)
      have hl := hs.length_le
      exact ⟨hs.cons_cons _, ⟨⟨hxy,hay,hp.1⟩, List.nodup_cons.mpr ⟨hnm,hp.2.1⟩,
        no_return hg hxy hay hp hnm (by omega) he⟩, by simp⟩

lemma path_ne (hp : path A x p b) (h : p ≠ []) : x ≠ b := by
  have last : b ∈ p.map Prod.snd := by
    have hw := hp.1
    clear hp
    induction p generalizing x with
    | nil => exact (h rfl).elim
    | cons e tail ih =>
      obtain ⟨y,a⟩ := e
      have htail : walk A a tail b := (show A x y ∧ A a y ∧ walk A a tail b from hw).2.2
      apply List.mem_cons.mpr
      by_cases hn : tail = []
      · subst tail
        exact Or.inl (show a = b from htail).symm
      · exact Or.inr (ih hn htail)
  intro he
  subst b
  exact (List.nodup_cons.mp hp.2.2).1 last

theorem common_unique {v w : Y} {a : X} (hg : girthGT A k) (hk : 2 ≤ k)
    (hvw : v ≠ w) (hxv : A x v) (hxw : A x w) (hav : A a v) (haw : A a w) :
    x = a := by
  by_contra h
  exact hg x [(v,a),(w,x)] (by simp) hk ⟨hxv,hav,haw,hxw,rfl⟩
    (by simp [hvw]) (by simp [Ne.symm h])

end Theta

