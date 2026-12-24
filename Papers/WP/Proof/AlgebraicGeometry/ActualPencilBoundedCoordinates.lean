import Papers.WP.Proof.AlgebraicGeometry.ActualPencilWeightedRepresentatives

/-! The linearized equations in the finite pencil coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {K ι : Type} [Field K]

variable [Fintype ι] {B : Type} [CommRing B] [Algebra K[X] B]
    {w : ι → ℕ} {b : Basis ι K[X] B}

local notation "τ" => Algebra.traceForm K[X] B

variable [Algebra K B] [IsScalarTower K K[X] B]

def bounded (w : ι → ℕ) (b : Basis ι K[X] B) :
    Submodule K (cycles K[X] B) where
  carrier := {c | TableFits w b 0 c.val}
  zero_mem' := by
    intro i j k
    change Bound _ _ (b.repr (0 : B) k)
    rw [map_zero]
    exact Bound.zero _ _
  add_mem' := by
    intro c d hc hd i j
    exact (hc i j).add (hd i j)
  smul_mem' := by
    intro r c hc i j k
    change Bound _ _ (b.repr (r • c.val (b i) (b j)) k)
    change Bound _ _ ((b.repr.restrictScalars K) (r • c.val (b i) (b j)) k)
    rw [map_smul, Finsupp.smul_apply]
    exact (hc i j k).smul r

omit [Fintype ι] in
theorem bounded_mem (c : cycles K[X] B) :
    c ∈ bounded w b ↔ ∀ i j k,
      Bound (w i + w j) (w k) (b.repr (c.val (b i) (b j)) k) := by
  change (∀ i j k, Bound (0 + w i + w j) _ _) ↔ _
  simp only [zero_add]

def readEntries (w : ι → ℕ) (b : Basis ι K[X] B) :
    bounded w b →ₗ[K] interval (LinearEquiv.refl K (ι × ι × ι → K[X]))
      (fun a => w a.1 + w a.2.1) (fun a => w a.2.2) where
  toFun c := ⟨fun a => b.repr (c.val.val (b a.1) (b a.2.1)) a.2.2,
    fun _ => (bounded_mem _).mp c.property _ _ _⟩
  map_add' := by
    intro c d
    apply Subtype.ext
    funext a
    exact DFunLike.congr_fun (map_add b.repr (c.val.val (b a.1) (b a.2.1))
      (d.val.val (b a.1) (b a.2.1))) _
  map_smul' := by
    intro r c
    apply Subtype.ext
    funext a
    exact DFunLike.congr_fun (map_smul (b.repr.restrictScalars K) r (c.val.val (b a.1) (b a.2.1))) _

omit [Fintype ι] in
theorem read_injective : Function.Injective (readEntries w b) := by
  intro c d h
  apply Subtype.ext
  apply Subtype.ext
  apply b.ext
  intro i
  apply b.ext
  intro j
  apply b.repr.injective
  ext1 k
  exact congrFun (congrArg Subtype.val h) (i, j, k)

omit [Fintype ι] in
instance bounded_finite [Finite ι] : Module.Finite K (bounded w b) :=
  Module.Finite.of_injective _ read_injective

section

variable {J : Type} (e : Basis (Option J) K[X] B) (ho : e none = 1) [Finite J]

def readChanges : changes K[X] B →ₗ[K] J × Option J → K[X] where
  toFun f := fun i => e.repr (f.val (e (some i.1))) i.2
  map_add' := by
    intro f g
    funext i
    exact DFunLike.congr_fun (map_add e.repr (f.val (e (some i.1))) (g.val (e (some i.1)))) _
  map_smul' := by
    intro r f
    funext i
    exact DFunLike.congr_fun (map_smul (e.repr.restrictScalars K) r (f.val (e (some i.1)))) _

include ho in
theorem readChanges_bijective : Function.Bijective (readChanges e) := by
  constructor
  · intro f g h
    apply Subtype.ext
    apply e.ext
    rintro (_ | i)
    · rw [ho]
      exact f.property.trans g.property.symm
    apply e.repr.injective
    ext1 j
    exact congrFun h (i, j)
  intro a
  let v : Option J → B
    | none => 0
    | some i => e.equivFun.symm (fun j => a (i, j))
  let f := e.constr K[X] v
  have hf (i) : f (e i) = v i := e.constr_basis _ _ i
  refine ⟨⟨f, by change f 1 = 0; rw [← ho, hf]⟩, ?_⟩
  funext i
  change e.repr (f (e (some i.1))) i.2 = _
  rw [hf]
  exact congrFun (e.equivFun.apply_symm_apply (fun j => a (i.1, j))) _

def changeCoordinates : changes K[X] B ≃ₗ[K] J × Option J → K[X] :=
  LinearEquiv.ofBijective _ (readChanges_bijective e ho)

def boundedChanges (u : Option J → ℕ) :
    Submodule K (changes K[X] B) :=
  interval (changeCoordinates e ho) (fun i => u (some i.1)) (fun i => u i.2)

theorem change_iff (u : Option J → ℕ) (f : changes K[X] B) :
    f ∈ boundedChanges e ho u ↔ ChangeFits u e 0 f.val := by
  constructor
  · intro h
    rintro (_ | i) j
    · rw [ho, show f.val 1 = 0 from f.property, map_zero]
      exact Bound.zero _ _
    rw [zero_add]
    exact h (i, j)
  intro h i
  have := h (some i.1) i.2
  rw [zero_add] at this
  exact this

end

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
