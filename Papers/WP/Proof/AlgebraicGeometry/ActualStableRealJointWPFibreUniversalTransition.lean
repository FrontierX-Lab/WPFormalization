import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreUniversalParameter

/-! The three-point generator and the universal cotangent chart use the same conormal map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open IsManifold
namespace Sphere.Universal

variable {qₙ : ℕ}

local notation "h₄" => (stable_count qₙ)
local notation "h₅" => (stable_count (qₙ + 1))
local notation "C₅" => StableMarkedCurveFamily K₀ 0 (qₙ + 4)
variable (C : StableMarkedCurveFamily K₀ 0 (qₙ + 4)) [Smooth C.prestable.projection]
    (A : AtMark C) (x : Retained.Chart C 0) (r : unit K₀ ≅ markedCotangent C 0)
local notation "L" => loc h₅ C false
local notation "p" => parametrization h₅ (C := C) A.D
local notation "k" => coordinate h₅ (C := C) A.D

open Scheme.IdealSheafData

variable (D : StableMarkedCurveFamily K₀ 0 (qₙ + 4)) [Smooth D.prestable.projection]
    (B : AtMark D) (y : Retained.Chart D 0) (s : unit K₀ ≅ markedCotangent D 0)
    {h l} (a : actualStableSelectedMarks (three (stable_count (qₙ + 1))) C h ⟶
      actualStableSelectedMarks (three (stable_count (qₙ + 1))) D l)

local notation "e₃" => asIso a
local notation "f₃" => Iso.hom (MarkedFamilyIso.iso (Iso.inv (e₃)))
local notation "u₀" => sectionAt C 0
local notation "v₀" => sectionAt D 0

local notation "L'" => loc h₅ D false
local notation "h₃" => AtMark.frameFactor (e₃) r s

def normalizedValue := deriv (normalizedPath C A) 0 * A.frameValue x r

theorem path_points : ∀ᶠ w in 𝓝 0, A.D.point (normalizedPath C A w) = (L w).point := by
  filter_upwards [path_near C A] with w hw
  exact (coordinate_spec h₅ A.D hw).2

omit [Smooth C.prestable.projection] [Smooth D.prestable.projection] in
theorem factor_universal (i : y.U.val ≤ (f₃) ⁻¹ᵁ x.U.val) (u : y.valuesˣ)
    (hu : (f₃).appLE _ _ i x.t = y.t * (u : y.values)) :
    (x.psiUnit r : ℂ) * (y.image u : ℂ) = (h₃) * (y.psiUnit s : ℂ) := by
  have hf : (v₀) ≫ (f₃) = 𝟙 _ ≫ (u₀) :=
    ((e₃).inv.marks 0).trans (Category.id_comp _).symm
  have hp := x.psi_transport y (f₃) (𝟙 _) hf i u hu (overId (e₃) 0)
    (overId_hom (e₃) 0) r s
  rw [Spec.preimage_id] at hp
  exact congrArg Units.val (hp.trans
    (congrArg (fun c => Units.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.toMonoidHom c *
      y.psiUnit s) (overId_coefficient (e₃) 0 r s)))

theorem test_path (i : y.U.val ≤ (f₃) ⁻¹ᵁ x.U.val) (u : y.valuesˣ)
    (hu : (f₃).appLE _ _ i x.t = y.t * (u : y.values)) :
    A.D.readOn x.t ∘ normalizedPath C A =ᶠ[𝓝 0]
      (fun v => B.D.readOn y.t v * B.D.readOn u.val v) ∘ normalizedPath D B := by
  have ht := (path_analytic D B).continuousAt.tendsto
  rw [path_zero] at ht
  filter_upwards [path_points C A, path_points D B,
    ht.eventually (B.D.on_open (mem_closedBall_self B.D.pos.le) (B.inside y))]
    with w hw hv hm
  let v := normalizedPath D B w
  have he : A.D.point (normalizedPath C A w) = B.D.point v ≫ (f₃) := by
    rw [hw, show B.D.point v = _ from hv]
    exact (firstThree_loc D C (e₃).inv w).symm
  have h : ⊤ ≤ A.D.point (normalizedPath C A w) ⁻¹ᵁ x.U.val := by
    rw [he]
    exact hm.trans ((B.D.point v).preimage_mono i)
  have he' : A.D.readOn x.t (normalizedPath C A w) =
      actualMarkedOpenEvaluation (B.D.point v) y.U.val hm ((f₃).appLE _ _ i x.t) := by
    rw [A.D.readOn_eq _ h]
    revert h
    rw [he]
    intro h
    have hp : (f₃).appLE _ _ i ≫ (B.D.point v).appLE _ _ hm =
        (B.D.point v ≫ (f₃)).appLE _ _ h := by rw [Scheme.Hom.appLE_comp_appLE]
    exact congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (ConcreteCategory.congr_hom hp.symm x.t)
  rw [Function.comp_apply, Function.comp_apply, he', hu, map_mul,
    B.D.readOn_eq y.t hm, B.D.readOn_eq u.val hm]

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
