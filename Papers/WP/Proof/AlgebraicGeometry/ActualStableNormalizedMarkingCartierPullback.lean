import Papers.WP.Proof.AlgebraicGeometry.ActualStableNormalizedMarkedIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierAffineRefinementInsideOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealLocalEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicTwist

/-! The original full marking ideal pulls back to its actual effective
Cartier ideal on the original normalized component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.OriginalMarkedCartier

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 850000 in
-- Cancel the same regular local conductor equation on both true ideals.
/-- If a product and one factor have regular principal equations, the
remaining factor has a regular principal equation. -/
theorem actualIdeal_hasRegularPrincipalEquation_of_mul_span {R : Type} [CommRing R]
    (J : Ideal R) (c d : R) (hc : IsRegular c) (hd : IsRegular d)
    (h : Ideal.span {d} = Ideal.span {c} * J) :
    ∃ r : R, J = Ideal.span {r} ∧ IsRegular r := by
  have hz : d ∈ Ideal.span {c} * J := h ▸ Ideal.mem_span_singleton_self d
  obtain ⟨r, hr, hcr⟩ := Ideal.mem_span_singleton_mul.mp hz
  have hR : IsLeftRegular r := by
    intro x y hxy
    apply hd.left
    change d * x = d * y
    change r * x = r * y at hxy
    rw [← hcr, mul_assoc, mul_assoc, hxy]
  refine ⟨r, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem J).mpr hr),
    ⟨hR, hR.right_of_commute (fun _ ↦ Commute.all _ _)⟩⟩
  intro x hx
  have hcx : c * x ∈ Ideal.span {d} := h.symm ▸
    Ideal.mem_span_singleton_mul.mpr ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hcx
  have he : c * x = c * (a * r) := by
    rw [← mul_assoc, mul_comm c a, mul_assoc, hcr]
    exact ha.symm
  exact Ideal.mem_span_singleton'.mpr ⟨a, (hc.left he).symm⟩

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g m n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g m)
  [IsReduced F.prestable.curve] [IsNoetherian F.prestable.curve]
  (e : Fin (n + 1) ≃ IrreducibleComponent F.prestable.curve) (j : Fin (n + 1))

private abbrev q := F.prestable.projection
private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := Sigma.ι
  (fun k ↦ actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))) j ≫
    actualReducedCurveComponentNormalizationMap e
private instance : IsProper (q F) := F.prestable.proper
private abbrev δ := actualNormalizedComponentSpecialDivisorι (q F) e F.prestable.marks j
  F.prestable.section_eq
private abbrev d := actualNormalizedComponentConductorι (q F) e j
private abbrev J := (actualStableMarkingDivisorIdeal F).comap (v F e j)

set_option maxHeartbeats 2000000 in
-- Choose a common affine neighborhood of the two true Cartier equations.
/-- The pullback of the original marking ideal to the actual normalized
component has its actual regular principal local equations. -/
theorem actualStableNormalizedMarkingIdeal_effectiveCartier
    (hNodal : AtWorstNodal (q F)) (hDim : topologicalKrullDim F.prestable.curve ≤ 1)
    (x : N F e j) :
    ∃ (U : (N F e j).affineOpens) (r : Γ(N F e j, U.val)), x ∈ U.val ∧
      (J F e j).ideal U = Ideal.span {r} ∧ r ∈ nonZeroDivisorsRight Γ(N F e j, U.val) := by
  obtain ⟨V, c₀, hxV, hC, hc₀⟩ := actualNormalizedComponentConductor_effectiveCartier
    (q F) e j hNodal hDim x
  obtain ⟨U, d₀, hx, hUV, hD, hd⟩ := exists_actualCartierAffineRefinementInsideOpen (δ F e j).ker
    (actualNormalizedComponentSpecialDivisor_effectiveCartier (q F) e F.prestable.marks j
      F.prestable.section_eq hNodal hDim) hxV
  obtain ⟨W, c, hxW, hWU, hC', hc⟩ := exists_actualCartierAffineRefinementInsideOpen (d F e j).ker
    (actualNormalizedComponentConductor_effectiveCartier (q F) e j hNodal hDim) hx
  let a : W.val ⟶ U.val := homOfLE hWU
  let ρ := ((N F e j).presheaf.map a.op).hom
  let _ := ρ.toAlgebra
  have hr : ρ.Etale := by
    let i := actualAffineSubopenMap U.property W.property hWU
    have hi : i = Spec.map (CommRingCat.ofHom ρ) :=
      ActualRelativeCanonicalModuleFrame.actualAffineSubopenMap_eq_Spec_map
        U.property W.property hWU
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp (hi ▸ inferInstanceAs (Etale i))
  let _ : Algebra.Etale Γ(N F e j, U.val) Γ(N F e j, W.val) := hr
  let d' := ρ d₀
  have hd' : IsRegular d' :=
    actualRegularPrincipalEquation_algebraMap Γ(N F e j, U.val) d₀ hd Γ(N F e j, W.val)
  have hD' : (δ F e j).ker.ideal W = Ideal.span {d'} := by
    rw [← (δ F e j).ker.map_ideal (U := W) hWU, hD]
    change (Ideal.span {d₀}).map ρ = _
    rw [Ideal.map_span, Set.image_singleton]
  have hProduct := congrArg (fun I : (N F e j).IdealSheafData ↦ I.ideal W)
    (actualStableNormalizedSpecialDivisor_ideal_eq_conductor_mul_marking F e j hNodal)
  change (δ F e j).ker.ideal W = (d F e j).ker.ideal W * (J F e j).ideal W at hProduct
  rw [hC', hD'] at hProduct
  obtain ⟨r, h, hreg⟩ := actualIdeal_hasRegularPrincipalEquation_of_mul_span _ c d' hc hd' hProduct
  exact ⟨W, r, hxW, h, isRightRegular_iff_mem_nonZeroDivisorsRight.mp hreg.right⟩

set_option maxHeartbeats 1850000 in
-- The actual Cartier base-change morphism compares the two original closed marking subschemes.
/-- The original Cartier marking module pulls back to the module of its
actual closed marking divisor on the genuine original normalized component. -/
def actualStableNormalizedMarkingIdeal_pullbackIso
    (hNodal : AtWorstNodal (q F)) (hDim : topologicalKrullDim F.prestable.curve ≤ 1) :
    (Scheme.Modules.pullback (v F e j)).obj (actualStableMarkingIdealModule F) ≅
      ideal (J F e j).subschemeι := by
  let i := (actualStableMarkingDivisorIdeal F).subschemeι
  let k := (J F e j).subschemeι
  let b := (actualStableMarkingDivisorIdeal F).comapIso (v F e j)
  let l := b.hom ≫ pullback.snd (v F e j) i
  have hK : b.hom ≫ pullback.fst (v F e j) i = k :=
    (actualStableMarkingDivisorIdeal F).comapIso_hom_fst (v F e j)
  have hP : k ≫ v F e j = l ≫ i := by
    rw [← hK, Category.assoc,
      pullback.condition, ← Category.assoc]
  have hI : k.ker = i.ker.comap (v F e j) := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
  let β := beta i k (v F e j) l hP
  let _ : IsIso β := cartierBeta_isIso_of_regular_local_equations i k (v F e j) l hP hI
    (by simpa only [i, Scheme.IdealSheafData.ker_subschemeι] using
      actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base F)
    (by simpa only [k, Scheme.IdealSheafData.ker_subschemeι] using
      actualStableNormalizedMarkingIdeal_effectiveCartier F e j hNodal hDim)
  exact asIso β

end WP.AlgebraicGeometry.MarkedCurves
