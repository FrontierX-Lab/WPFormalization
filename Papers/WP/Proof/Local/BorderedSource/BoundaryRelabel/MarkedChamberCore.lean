import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberRestriction
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.OriginalCoreOrbitBounds
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates

/-! Finite area and a geometric supporting half-plane for the restricted
literal chamber group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.FGCore
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.ConvexDomain

theorem restrictMarkedHolonomy_range_le {R S : CofiniteSurfaceGroup}
    (inclusion : Deck S.val →* Deck R.val) (rho : Representation R) :
    (restrictMarkedHolonomy inclusion rho).hom.range ≤ rho.hom.range := by
  rintro p ⟨b,rfl⟩
  exact ⟨inclusion b,rfl⟩

theorem restrictMarkedHolonomy_discrete {R S : CofiniteSurfaceGroup}
    (inclusion : Deck S.val →* Deck R.val) (rho : Representation R)
    (hR : DiscreteTopology rho.hom.range) :
    DiscreteTopology (restrictMarkedHolonomy inclusion rho).hom.range :=
  DiscreteTopology.of_subset hR (restrictMarkedHolonomy_range_le inclusion rho)

theorem restrictMarkedHolonomy_torsionFree {R S : CofiniteSurfaceGroup}
    (inclusion : Deck S.val →* Deck R.val) (rho : Representation R)
    (hR : TorsionFree rho.hom.range) :
    TorsionFree (restrictMarkedHolonomy inclusion rho).hom.range := by
  intro b m hm hp
  let J := Subgroup.inclusion (restrictMarkedHolonomy_range_le inclusion rho)
  have hJ : J b ^ m = 1 := by rw [← map_pow,hp,map_one]
  apply Subtype.ext
  exact congrArg (fun b : rho.hom.range => (b : PSL2)) (hR (J b) m hm hJ)

private theorem coefficient_nonpos_of_ratio_upper_bound (a b c : ℝ)
    (h : ∀ r : ℝ, 0 < r → a * r + b / r ≤ c) : a ≤ 0 := by
  by_contra! ha
  let r := max 1 ((c + |b| + 1) / a)
  have hr₁ : 1 ≤ r := le_max_left _ _
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have har : c + |b| + 1 ≤ a * r := by
    have hh := (div_le_iff₀ ha).mp (le_max_right 1 ((c + |b| + 1) / a))
    rwa [mul_comm] at hh
  have hb : -|b| ≤ b / r := by
    apply (le_div_iff₀ hr).mpr
    have h : -|b| * r ≤ -|b| := by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hr₁ (neg_nonpos.mpr (abs_nonneg b))
    exact h.trans (neg_abs_le b)
  linarith only [har,hb,h r hr]

private theorem axis_ratio_upper_bound_implies_nonpositive (A : SL(2, ℝ)) (c : ℝ)
    (h : ∀ t : ℝ, (A • axis t).re / (A • axis t).im ≤ c) :
    ∀ t : ℝ, (A • axis t).re ≤ 0 := by
  let a := A 0 0 * A 1 0
  let b := A 0 1 * A 1 1
  have hExp (t : ℝ) : a * Real.exp t + b / Real.exp t ≤ c := by
    simpa only [a,b,WP.Geometry.HyperbolicCollar.smul_axis_re_div_im] using h t
  have hAll (r : ℝ) (hr : 0 < r) : a * r + b / r ≤ c := by
    simpa only [Real.exp_log hr] using hExp (Real.log r)
  have ha := coefficient_nonpos_of_ratio_upper_bound a b c hAll
  have hb : b ≤ 0 := by
    apply coefficient_nonpos_of_ratio_upper_bound b a c
    intro r hr
    simpa only [div_inv_eq_mul,div_eq_mul_inv,inv_inv,add_comm] using hAll r⁻¹ (inv_pos.mpr hr)
  intro t
  suffices h : (A • axis t).re / (A • axis t).im ≤ 0 by
    simpa only [zero_mul] using (div_le_iff₀ (A • axis t).im_pos).mp h
  rw [WP.Geometry.HyperbolicCollar.smul_axis_re_div_im]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha (Real.exp_pos t).le)
    (div_nonpos_of_nonpos_of_nonneg hb (Real.exp_pos t).le)

private theorem lifted_axisSet_eq_range {K : Subgroup PSL2} (l : SL2Lift K) (g : K)
    (hg : IsAxial (g : PSL2)) :
    ∃ P : SL(2, ℝ), axisSet (g : PSL2) = range (conjugateAxis P) := by
  let A : l.group := l.equivalence.symm g
  have he : (l.equivalence A : PSL2) = (g : PSL2) := congrArg Subtype.val
    (l.equivalence.apply_symm_apply g)
  have hAx : 2 < |Matrix.trace (A : SL(2, ℝ)).val| :=
    (isAxial_mk_iff _).mp (((l.projects A).trans he).symm ▸ hg)
  let P := conjugator (A : SL(2, ℝ)) hAx
  refine ⟨P,axisSet_eq_range _ _ (isometry_conjugateAxis P) _ (translationLength_pos _ hAx) ?_⟩
  intro t
  rw [← he, ← l.projects A]
  exact hyperbolicAxis_translates _ hAx t

/-- A finite signed bound for one original orbit yields a true half-plane
with the specified full axial line on the frontier of the literal core. -/
theorem actual_chamber_axis_frontier_of_signed_orbit_bound
    (K : Subgroup PSL2) (l : SL2Lift K) (o : ℍ) (P : SL(2, ℝ)) (c : ℝ) (hc : 0 ≤ c)
    (hOrb : ∀ k : K, (P⁻¹ • (k • o)).re ≤ c * (P⁻¹ • (k • o)).im)
    (g : K) (hg : IsAxial (g : PSL2))
    (hAxis : axisSet (g : PSL2) = range (conjugateAxis P)) :
    axisSet (g : PSL2) ⊆ frontier (coreDomain K) := by
  let H : Set ℍ := {z | (P⁻¹ • z).re ≤ 0}
  have hZero : coreDomain K ⊆ H := by
    apply hull_minimal _ _ (isClosed_le (UpperHalfPlane.continuous_re.comp
      (isometry_smul ℍ P⁻¹).continuous) continuous_const)
    · apply geodesicallyConvex_smul_preimage {z : ℍ | z.re ≤ 0} _ P⁻¹
      simpa only [zero_mul] using geodesic_convex_signed_frame_bound (c := 0) le_rfl
    · intro z hz
      obtain ⟨b,hb⟩ := mem_iUnion.mp hz
      obtain ⟨hB,hzb⟩ := mem_iUnion.mp hb
      obtain ⟨D,hD⟩ := lifted_axisSet_eq_range l b hB
      obtain ⟨t,rfl⟩ := hD ▸ hzb
      have hR (u : ℝ) : (((P⁻¹ * D) • axis u)).re / (((P⁻¹ * D) • axis u)).im ≤ c := by
        rw [mul_smul]
        apply (div_le_iff₀ (P⁻¹ • D • axis u).im_pos).mpr
        exact framed_orbit_bound_holds_on_original_core K o P hc hOrb
          (axisSet_subset_core K b.val b.property hB (hD.symm ▸ mem_range_self u))
      change (P⁻¹ • (D • axis t)).re ≤ 0
      rw [← mul_smul]
      exact axis_ratio_upper_bound_implies_nonpositive (P⁻¹ * D) c hR t
  let E := (Homeomorph.smul P⁻¹ : ℍ ≃ₜ ℍ).trans planeCoordinates
  let f := Prod.fst ∘ E
  have hOpen : IsOpenMap f := isOpenMap_fst.comp E.isOpenMap
  have hCont : Continuous f := continuous_fst.comp E.continuous
  have hPre : H = f ⁻¹' Iic 0 := by
    ext z
    change (P⁻¹ • z).re ≤ 0 ↔ (P⁻¹ • z).re / (P⁻¹ • z).im ≤ 0
    have h : (P⁻¹ • z).re / (P⁻¹ • z).im ≤ 0 ↔ (P⁻¹ • z).re ≤ 0 * (P⁻¹ • z).im :=
      div_le_iff₀ (P⁻¹ • z).im_pos
    simpa only [zero_mul] using h.symm
  intro z hz
  refine ⟨subset_closure (axisSet_subset_core K g.val g.property hg hz),?_⟩
  obtain ⟨t,rfl⟩ := hAxis ▸ hz
  intro hi
  have hm := interior_mono hZero hi
  rw [hPre,← hOpen.preimage_interior_eq_interior_preimage hCont,interior_Iic] at hm
  change (P⁻¹ • (P • axis t)).re / (P⁻¹ • (P • axis t)).im < 0 at hm
  simp only [inv_smul_smul,axis_re,zero_div,lt_irrefl] at hm

#print axioms restrictMarkedHolonomy_discrete
#print axioms restrictMarkedHolonomy_torsionFree
#print axioms actual_chamber_axis_frontier_of_signed_orbit_bound

end WP.V5.BoundaryRelabelProposal
