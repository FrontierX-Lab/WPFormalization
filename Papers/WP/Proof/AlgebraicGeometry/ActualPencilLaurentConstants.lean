import Papers.WP.Proof.AlgebraicGeometry.ActualPencilLaurentWindows
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections

/-! The common degree-zero Laurent coefficient is the actual structure constant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace WP.Geometry
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad
open WP.AlgebraicGeometry.MarkedCurves.SocleCover

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame

open Laurent

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    {C : Coordinates X} {m r : ℕ} (B : AffineFrame q C (weight m r) none)

local notation "U" => C.U
local notation "V" => C.V
local notation "W" => C.U ⊓ C.V

include B in
private theorem overlap_injective :
    Function.Injective (res (show W ≤ ⊤ from le_top)) := by
  intro x y h
  let D : Bool → X.Opens | false => U | true => V
  have hD : iSup D = ⊤ := by simpa only [iSup_bool_eq, D, sup_comm] using C.cover
  apply X.sheaf.eq_of_locally_eq' D ⊤ (fun _ => homOfLE le_top) hD.ge x y
  intro j
  cases j
  · apply B.restrictions.1
    change res inf_le_left (res le_top x) = res inf_le_left (res le_top y)
    rw [res_res, res_res]
    exact h
  · apply B.restrictions.2
    change res inf_le_right (res le_top x) = res inf_le_right (res le_top y)
    rw [res_res, res_res]
    exact h

private theorem constant (z : Coeff m r K) (hx : z ∈ Plus m r K) (hy : z ∈ Minus m r K) :
    z = Finsupp.single (none, 0) (z (none, 0)) := by
  have h : z ∈ Plus m r K ⊓ Minus m r K := ⟨hx, hy⟩
  rw [Plus, Minus, ← Finsupp.supported_inter, Laurent.inter, Finsupp.mem_supported'] at h
  ext p
  by_cases hp : p = (none, 0)
  · rw [hp, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hp, h p hp]

include B in
/-- On the whole given scheme, every regular function is a unique ground constant. -/
theorem constants : Function.Bijective (GroundSections.constants q) := by
  let _ : Algebra K Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
  obtain ⟨w, hw, hu, hv⟩ := B.laurent
  let R := res (show W ≤ ⊤ from le_top)
  have hk (k : K) : w (R (GroundSections.constants q k)) = Finsupp.single (none, 0) k := by
    have hh : R (GroundSections.constants q k) = k • (1 : Γ(X, W)) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hh, map_smul, hw, Finsupp.smul_single, smul_eq_mul, mul_one]
  constructor
  · intro a b e
    have h := congrArg (fun x => w (R x)) e
    dsimp only at h
    rw [hk, hk] at h
    exact Finsupp.single_injective _ h
  · intro x
    have hx : w (R x) ∈ Plus m r K := by
      refine (hu _).mpr ⟨res le_top x, ?_⟩
      rw [left, res_res]
    have hy : w (R x) ∈ Minus m r K := by
      refine (hv _).mpr ⟨res le_top x, ?_⟩
      rw [right, res_res]
    refine ⟨w (R x) (none, 0), B.overlap_injective (w.injective ?_)⟩
    exact (hk _).trans (constant _ hx hy).symm

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame
