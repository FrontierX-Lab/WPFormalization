import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Closure

/-! Words in the actual oriented seam maps, with their source and target
pieces retained. A shortest word has no immediate cancellation across a
common cuff. -/

set_option autoImplicit false
open Set

namespace WP.V5.Stage1.DisjointCarriers.GraphSeam

variable {V E G : Type*} [Group G]

/-- Algebraic data already supplied by the placed cuts and the exact
conjugacy of their cyclic cuff subgroups. -/
structure Algebra (V E G : Type*) [Group G] where
  origin : E → V
  reverse : E → E
  reverse_reverse : ∀ e, reverse (reverse e) = e
  group : V → Subgroup G
  cuff : E → Subgroup G
  cuff_le : ∀ e, cuff e ≤ group (origin e)
  transition : E → G
  transition_reverse : ∀ e, transition (reverse e) = (transition e)⁻¹
  cuff_conjugate : ∀ e x, x ∈ cuff (reverse e) →
    transition e * x * (transition e)⁻¹ ∈ cuff e

variable (A : Algebra V E G)

/-- A word from the right-hand piece to the left-hand piece. The step
uses the actual seam map from `reverse e` to `e`. -/
inductive Word : V → V → Type _
  | here (v : V) (a : A.group v) : Word v v
  | step {v : V} (e : E) (a : A.group (A.origin e))
      (tail : Word (A.origin (A.reverse e)) v) : Word (A.origin e) v

variable {A}

namespace Word

@[simp] def eval : {a b : V} → Word A a b → G
  | _,_,.here _ x => x.val
  | _,_,.step e x tail => x.val * A.transition e * eval tail

@[simp] def crossings : {a b : V} → Word A a b → ℕ
  | _,_,.here _ _ => 0
  | _,_,.step _ _ tail => crossings tail + 1

def Shortest {a b : V} (w : Word A a b) : Prop :=
  ∀ v : Word A a b, v.eval = w.eval → w.crossings ≤ v.crossings

private def leftMul {a b : V} (g : A.group a) : Word A a b → Word A a b
  | .here x h => .here x (g * h)
  | .step e h tail => .step e (g * h) tail

@[simp] private theorem leftMul_eval {a b : V} (g : A.group a) (w : Word A a b) :
    (w.leftMul g).eval = g.val * w.eval := by
  cases w <;> simp [leftMul,mul_assoc]

@[simp] private theorem leftMul_crossings {a b : V} (g : A.group a) (w : Word A a b) :
    (w.leftMul g).crossings = w.crossings := by cases w <;> rfl

private def castLeft {a b c : V} (h : a = b) (w : Word A a c) : Word A b c := h ▸ w

@[simp] private theorem castLeft_eval {a b c : V} (h : a = b) (w : Word A a c) :
    (w.castLeft h).eval = w.eval := by subst b; rfl

@[simp] private theorem castLeft_crossings {a b c : V} (h : a = b) (w : Word A a c) :
    (w.castLeft h).crossings = w.crossings := by subst b; rfl

/-- Multiplication follows the original seams and combines successive
factors in the common intermediate vertex group. -/
def append : {a b c : V} → Word A a b → Word A b c → Word A a c
  | _,_,_,.here _ h, tail => tail.leftMul h
  | _,_,_,.step e h tail, w => .step e h (tail.append w)

@[simp] theorem append_eval {a b c : V} (u : Word A a b) (v : Word A b c) :
    (u.append v).eval = u.eval * v.eval := by
  induction u with
  | here => simp [append]
  | step _ _ _ ih => simp [append,ih,mul_assoc]

theorem shortest_tail {v : V} (e : E) (g : A.group (A.origin e))
    (w : Word A (A.origin (A.reverse e)) v) (h : (Word.step e g w).Shortest) : w.Shortest := by
  intro u he
  exact Nat.le_of_succ_le_succ (h (.step e g u) (by simp [he]))

private theorem cancel_two_steps {v : V} (e : E) (g : A.group (A.origin e))
    (h : A.group (A.origin (A.reverse e))) (hh : h.val ∈ A.cuff (A.reverse e))
    (w : Word A (A.origin (A.reverse (A.reverse e))) v) :
    ¬ (Word.step e g (Word.step (A.reverse e) h w)).Shortest := by
  let c : A.group (A.origin e) :=
    ⟨A.transition e * h.val * (A.transition e)⁻¹, A.cuff_le e (A.cuff_conjugate e h.val hh)⟩
  let p := (w.castLeft (congrArg A.origin (A.reverse_reverse e))).leftMul (g * c)
  have hp : p.eval = (Word.step e g (Word.step (A.reverse e) h w)).eval := by
    simp only [p,c,leftMul_eval,castLeft_eval,Subgroup.coe_mul,eval,A.transition_reverse]
    simp only [mul_assoc]
  intro hSmall
  have hLen := hSmall p hp
  simp only [p,leftMul_crossings,castLeft_crossings,crossings] at hLen
  omega

theorem shortest_no_backtrack {v : V} (e : E) (g : A.group (A.origin e))
    (h : A.group (A.origin (A.reverse e)))
    (w : Word A (A.origin (A.reverse (A.reverse e))) v)
    (hSmall : (Word.step e g (Word.step (A.reverse e) h w)).Shortest) :
    h.val ∉ A.cuff (A.reverse e) := fun hh => cancel_two_steps e g h hh w hSmall

theorem exists_shortest {a b : V} (w : Word A a b) :
    ∃ v : Word A a b, v.Shortest ∧ v.eval = w.eval := by
  classical
  let P (n : ℕ) := ∃ v : Word A a b, v.eval = w.eval ∧ v.crossings = n
  have h : ∃ n, P n := ⟨w.crossings,w,rfl,rfl⟩
  obtain ⟨v,hv,hn⟩ := Nat.find_spec h
  exact ⟨v,fun u hu => hn ▸ Nat.find_min' h ⟨u,hu.trans hv,rfl⟩,hv⟩

end Word

variable {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- Physical interior and exterior halfplanes and the properties used
by a reduced word. The source of these properties is the actual cuff
axis, its precise invariance and the original opposite-side seam map. -/
structure Geometry (A : Algebra V E G) (X : Type*) [TopologicalSpace X] [MulAction G X] where
  interior : V → Set X
  exterior : E → Set X
  preserves : ∀ v (g : A.group v), ∀ x ∈ interior v, g.val • x ∈ interior v
  disjoint_closed : ∀ e, Disjoint (interior (A.origin e)) (closure (exterior e))
  crossing : ∀ e x, x ∉ closure (exterior (A.reverse e)) → A.transition e • x ∈ exterior e
  precise : ∀ (e f : E), A.origin e = A.origin f → ∀ (g : A.group (A.origin e)),
    (e ≠ f ∨ g.val ∉ A.cuff e) →
    Disjoint ((fun x : X => g.val • x) '' exterior e) (closure (exterior f))

namespace Word

variable (P : Geometry A X)

def zone {a b : V} : Word A a b → Set X
  | .here v _ => P.interior v
  | .step e g _ => (fun x : X => g.val • x) '' P.exterior e

theorem zone_avoids_backtrack (e : E) (g : A.group (A.origin e)) {a b : V}
    (w : Word A a b) (h : a = A.origin (A.reverse e))
    (hMin : (Word.step e g (w.castLeft h)).Shortest) :
    Disjoint (w.zone P) (closure (P.exterior (A.reverse e))) := by
  cases w with
  | here v hval =>
    simp only [zone]
    exact h.symm ▸ P.disjoint_closed (A.reverse e)
  | @step v f hval tail =>
    change Disjoint ((fun x : X => hval.val • x) '' P.exterior f)
      (closure (P.exterior (A.reverse e)))
    apply P.precise f (A.reverse e) h hval
    by_cases hf : f = A.reverse e
    · subst f
      have hProof : h = rfl := Subsingleton.elim _ _
      rw [hProof] at hMin
      exact Or.inr (shortest_no_backtrack e g hval tail hMin)
    · exact Or.inl hf

/-- A shortest actual seam word with a crossing sends the source
interior into the final exterior translate. With zero crossings it
stays in the same piece. -/
theorem shortest_action_mem_zone {a b : V} (w : Word A a b) (hw : w.Shortest)
    {x : X} (hx : x ∈ P.interior b) : w.eval • x ∈ w.zone P := by
  induction w with
  | here v a => exact P.preserves v a x hx
  | step e g w ih =>
    have hDisj : Disjoint (w.zone P) (closure (P.exterior (A.reverse e))) :=
      zone_avoids_backtrack P e g w rfl hw
    have hNear := ih (shortest_tail e g w hw) hx
    have hSide := fun h => Set.disjoint_left.mp hDisj hNear h
    have hCross := P.crossing e (w.eval • x) hSide
    exact ⟨A.transition e • (w.eval • x), hCross,by simp only [eval,mul_smul]⟩

theorem exterior_translate_disjoint (e : E) (g : A.group (A.origin e)) :
    Disjoint ((fun x : X => g.val • x) '' P.exterior e) (P.interior (A.origin e)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩ hInterior
  have hyInterior : y ∈ P.interior (A.origin e) := by
    have h := P.preserves (A.origin e) g⁻¹ _ hInterior
    simpa only [Subgroup.coe_inv,inv_smul_smul] using h
  exact Set.disjoint_left.mp (P.disjoint_closed e) hyInterior (subset_closure hy)

/-- No reduced nonempty sequence of the original seam crossings has an
interior return. If a word gives an interior-to-interior identification,
its source and target coincide and its element is in that vertex group. -/
theorem eq_and_eval_mem_group_of_interior_image {a b : V} (w : Word A a b)
    {x : X} (hx : x ∈ P.interior b) (hy : w.eval • x ∈ P.interior a) :
    a = b ∧ w.eval ∈ A.group a := by
  obtain ⟨v,hv,hEq⟩ := exists_shortest w
  have hZone := shortest_action_mem_zone P v hv hx
  rw [← hEq] at hy ⊢
  cases v with
  | here u g => exact ⟨rfl,g.property⟩
  | step e g tail => exact (Set.disjoint_left.mp (exterior_translate_disjoint P e g) hZone hy).elim

end Word

/-- All specified vertex deck groups and directed stable letters generate
one subgroup in the common coordinate. -/
def generated (A : Algebra V E G) : Subgroup G := Subgroup.closure
  {g | (∃ v, g ∈ A.group v) ∨ ∃ e, A.transition e = g}

def Word.single (A : Algebra V E G) (e : E) : Word A (A.origin e) (A.origin (A.reverse e)) :=
  .step e 1 (.here _ 1)

@[simp] theorem Word.single_eval (A : Algebra V E G) (e : E) :
    (Word.single A e).eval = A.transition e := by simp [Word.single]

private theorem generator_word (A : Algebra V E G)
    (hConnect : ∀ a b : V, ∃ w : Word A a b, w.eval = 1)
    (a : V) {g : G} (hg : (∃ v, g ∈ A.group v) ∨ ∃ e, A.transition e = g) :
    ∃ w : Word A a a, w.eval = g := by
  rcases hg with ⟨v,hv⟩ | ⟨e,rfl⟩
  · obtain ⟨p,hp⟩ := hConnect a v
    obtain ⟨q,hq⟩ := hConnect v a
    exact ⟨p.append ((Word.here v ⟨g,hv⟩).append q),by simp [hp,hq]⟩
  · obtain ⟨p,hp⟩ := hConnect a (A.origin e)
    obtain ⟨q,hq⟩ := hConnect (A.origin (A.reverse e)) a
    exact ⟨p.append ((Word.single A e).append q),by simp [hp,hq]⟩

private theorem generator_inv (A : Algebra V E G) {g : G}
    (hg : (∃ v, g ∈ A.group v) ∨ ∃ e, A.transition e = g) :
    (∃ v, g⁻¹ ∈ A.group v) ∨ ∃ e, A.transition e = g⁻¹ := by
  rcases hg with ⟨v,hv⟩ | ⟨e,rfl⟩
  · exact Or.inl ⟨v,(A.group v).inv_mem hv⟩
  · exact Or.inr ⟨A.reverse e,A.transition_reverse e⟩

/-- When the spanning-tree seam maps are identities, each ambient
word can be read along a route between any two chosen original pieces. -/
theorem exists_route_of_mem_generated (A : Algebra V E G)
    (hConnect : ∀ a b : V, ∃ w : Word A a b, w.eval = 1)
    (a b : V) {g : G} (hg : g ∈ generated A) : ∃ w : Word A a b, w.eval = g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact hConnect a b
  | mul_left d hd _ _ ih =>
    obtain ⟨p,hp⟩ := generator_word A hConnect a hd
    obtain ⟨q,hq⟩ := ih
    exact ⟨p.append q,by simp [hp,hq]⟩
  | inv_mul_cancel d hd _ _ ih =>
    obtain ⟨p,hp⟩ := generator_word A hConnect a (generator_inv A hd)
    obtain ⟨q,hq⟩ := ih
    exact ⟨p.append q,by simp [hp,hq]⟩

/-- The ambient action gives no additional identifications on the actual
piece interiors, including between different original pieces. -/
theorem ambient_interior_return (P : Geometry A X)
    (hConnect : ∀ a b : V, ∃ w : Word A a b, w.eval = 1)
    {a b : V} {g : G} (hg : g ∈ generated A)
    {x : X} (hx : x ∈ P.interior b) (hy : g • x ∈ P.interior a) :
    a = b ∧ g ∈ A.group a := by
  obtain ⟨w,hw⟩ := exists_route_of_mem_generated A hConnect a b hg
  exact hw ▸ Word.eq_and_eval_mem_group_of_interior_image P w hx (hw.symm ▸ hy)

end WP.V5.Stage1.DisjointCarriers.GraphSeam
