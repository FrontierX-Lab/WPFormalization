import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePencilEquation
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePencilAvoidance
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLinePowerPencilAvoidance
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover

/-! On a stable geometric fibre, a generated degree gives a covering
pair of sections with affine nonvanishing loci. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

local notation "nv" => actualZariskiLinePowerSections_nonvanishing (opens F) (units F)

def Generated (m : ℕ) : Prop := ∀ x : X, ∃ s : Sections F m, x ∈ nv s

theorem frame_affine (i : Fin (A).size) : IsAffineOpen (W (opens F) i) := by
  rw [W, top_inf_eq]
  exact ((A).opens i).property

theorem stable_fibre : PrestableFieldFibre q g := by
  let p := pullback.fst q (𝟙 (pt K))
  have hp : p ≫ q = pullback.snd q (𝟙 _) := by
    rw [pullback.condition, Category.comp_id]
  have he : inv p ≫ pullback.snd q (𝟙 _) = q := by
    rw [← hp, IsIso.inv_hom_id_assoc]
  exact prestableFieldFibre_of_iso (F.prestable.geometricFibres K (𝟙 _)) (asIso p).symm he

theorem stable_reduced : IsReduced X := by
  let _ : IsProper q := F.prestable.proper
  let _ : Flat q := F.prestable.flat
  let _ : GeometricallyReduced q := F.prestable.reduced
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian q

theorem stable_noetherian : IsNoetherian X := by
  let _ : IsProper q := F.prestable.proper
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace (X) := QuasiCompact.compactSpace_of_compactSpace q
  exact ⟨⟩

variable [IsAlgClosed K] [CharZero K] (hr : 2 < 2 * g + n)
include hr

set_option maxHeartbeats 1500000 in
-- Use the actual normalization comparison on all components.
theorem positive_cover : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  let _ := stable_noetherian F
  let _ := stable_reduced F
  let : GeometricallyConnected (q) := F.prestable.connected
  let : Surjective (q) := inferInstance
  obtain ⟨x, _⟩ := (q).surjective (IsLocalRing.closedPoint K)
  let C := IrreducibleComponent (X)
  let : Finite C := (NoetherianSpace.finite_irreducibleComponents (α := ↥(X))).to_subtype
  let : Nonempty C :=
    ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := C)))
  let r := (finCongr hm.symm).trans (Fintype.equivFin C).symm
  exact actualStableGeometricLogarithmicProj_affinePositiveCover_of_normalizedComparisons
    F r A hr (actualStableNormalizedLogarithmicSpecialDivisorComparison_of_original F r)

theorem affine_section (z : Sections F e) (he : 0 < e) : IsAffineOpen (nv z) := by
  let _ : IsProper q := F.prestable.proper
  let _ : (X).IsSeparated := ⟨by rw [← terminal.comp_from (q)]; infer_instance⟩
  refine actualZariskiLineSectionProj_isAffineOpen_nonvanishing_of_affinePositiveSubcover
    (opens F) (units F) (frame_affine F) ?_ (unit F) q (positive_cover F hr) z he
  intro i j
  change IsAffineOpen ((⊤ : (X).Opens) ⊓ (opens F i ⊓ opens F j))
  rw [top_inf_eq]
  exact ((A).opens i).property.inf ((A).opens j).property

theorem pair (he : 0 < e) (hg : Generated F e) :
    ∃ s t : Sections F e, IsAffineOpen (nv s) ∧ IsAffineOpen (nv t) ∧ nv s ⊔ nv t = ⊤ := by
  let _ := stable_noetherian F
  let _ : IsProper q := F.prestable.proper
  let _ : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hq : Set.range (𝟙 (X)) = q ⁻¹' {IsLocalRing.closedPoint K} := by
    ext x
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨x,rfl⟩⟩
  obtain ⟨s,t,h⟩ := exists_actualZariskiLinePowerSection_coveringPencil_of_geometricClosedFibre
    (K := K) q (opens F) (units F) (𝟙 (X)) hq he (unit F) (stable_fibre F).dimension.le hg
  exact ⟨s,t,affine_section F hr s he,affine_section F hr t he,h⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
