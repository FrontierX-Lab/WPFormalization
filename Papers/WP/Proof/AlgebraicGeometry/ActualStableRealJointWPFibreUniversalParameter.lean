import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreUniversalScale

/-! A selected three-point arrow preserves the first marked ideal on all universal charts. -/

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

private theorem ideal_iso {X Y : Scheme.{0}} (I : X.IdealSheafData) (j : Y ≅ X) :
    I.comap j.hom = I.map j.inv := by
  refine le_antisymm (le_map_iff_comap_le.mpr ?_) ?_
  · rw [← comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have h := le_map_iff_comap_le.mp (le_refl (I.map j.inv))
  have h' := Scheme.IdealSheafData.comap_mono (f := j.hom) h
  change ((I.map j.inv).comap j.inv).comap j.hom ≤ I.comap j.hom at h'
  rwa [← comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id] at h'

omit [Smooth C.prestable.projection] [Smooth D.prestable.projection] in
theorem univ_parameter (i : y.U.val ≤ (f₃) ⁻¹ᵁ x.U.val) :
    ∃ u : y.valuesˣ, (f₃).appLE _ _ i x.t = y.t * (u : y.values) := by
  have he : (u₀).ker.comap (f₃) = (v₀).ker := by
    let j : D.prestable.curve ≅ C.prestable.curve := (e₃).inv.iso
    have hj : (u₀) ≫ j.inv = (v₀) := (e₃).inv.symm.marks 0
    exact (ideal_iso (u₀).ker j).trans
      ((Scheme.Hom.ker_comp _ _).symm.trans (congrArg Scheme.Hom.ker hj))
  have hu := actualAffinePrincipalIdeal_comap_appLE (f₃) (u₀).ker x.U.property y.U.property
    i x.t x.equation
  rw [he] at hu
  let t : Γ(D.prestable.curve, y.U.val) := (f₃).appLE _ _ i x.t
  have h' : Ideal.span {t} = Ideal.span {y.t} := hu.symm.trans y.equation
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (h' ▸
    show t ∈ Ideal.span {t} from Ideal.subset_span rfl)
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (h'.symm ▸
    show y.t ∈ Ideal.span {y.t} from Ideal.subset_span rfl)
  have hvw : v * w = 1 := by
    apply y.regular
    change y.t * (v * w) = y.t * 1
    rw [← mul_assoc, ← hv, ← hw, mul_one]
  exact ⟨⟨v, w, hvw, (mul_comm _ _).trans hvw⟩, hv⟩

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
