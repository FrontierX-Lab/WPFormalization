import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalPenaltyInfimum
import Papers.WP.Proof.External.ShortActualCutRealizationGeometry

/-! The original Appendix R penalized infimum on actual cut pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set MeasureTheory
open scoped BigOperators ENNReal Classical

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {T : MulticurveTopology.{u,v,w,z} G H}
  (A : AmbientRealization H) {hcomplete : ∀ g n X, (A.model g n X).surface.domain = univ}
  (Cuts : ActualCutRealizationData A T hcomplete) {g n : ℕ}
  (X : G.Moduli g n (fun _ => 0))

/-- Read exactly the boundary, cusp number and area of the same actual
connected proper piece, before substituting Gauss–Bonnet. -/
def actualProperCutPenalty (β : ℝ) (M : MarkedPenaltyCut T X) : ℝ :=
  let R := Cuts.cut M.orbit X M.geodesics M.orbit_mem
  let Q := R.piece M.centre
  (boundaryLength Q.boundary + β*Q.model.cusps)/(Q.model.surface.area univ).toReal

theorem actual_proper_cut_penalty_eq (β : ℝ) (M : MarkedPenaltyCut T X) :
    actualProperCutPenalty A Cuts X β M = M.ratio β := by
  let R := Cuts.cut M.orbit X M.geodesics M.orbit_mem
  let Q := R.piece M.centre
  let D := T.cut M.orbit
  let S := {e : Fin M.rank × Fin 2 // D.edgeVertex e=M.centre}
  have hUnique (i : Fin M.rank) : ∃! b : Fin 2, D.edgeVertex (i,b)=M.centre := M.centre_side i
  let eRank : S ≃ Fin M.rank := Equiv.ofBijective (fun s : S => s.val.1) ⟨by
    intro s t h
    change s.val.1 = t.val.1 at h
    obtain ⟨b,_,hb⟩ := hUnique s.val.1
    apply Subtype.ext
    have hs : s.val.2 = b := hb s.val.2 (by simpa only [Prod.mk.eta] using s.property)
    have ht : t.val.2 = b := hb t.val.2 (by
      rw [h]
      simpa only [Prod.mk.eta] using t.property)
    exact Prod.ext h (hs.trans ht.symm),
    by
      intro i
      obtain ⟨b,hb,_⟩ := hUnique i
      exact ⟨⟨(i,b),hb⟩,rfl⟩⟩
  let e := (R.halfSideEquiv M.centre).trans eRank
  have hBoundary : boundaryLength Q.boundary = M.perimeter := by
    unfold boundaryLength MarkedPenaltyCut.perimeter
    calc
      _ = ∑ j, H.length (M.geodesics (e j)) := Finset.sum_congr rfl (fun j _ => by
        rw [←Q.length_preserved, R.boundary_eq, A.length_eq]
        rfl)
      _ = _ := Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hCusps : Q.model.cusps = M.cusps := by
    simpa only [Fintype.card_fin,MarkedPenaltyCut.cusps,CutGraphData.cuspCount]
      using Fintype.card_congr (R.cuspEquiv M.centre)
  have hDegree : Q.model.boundaries = CutGraphData.degree D M.centre := by
    simpa only [Fintype.card_fin,CutGraphData.degree] using Fintype.card_congr (R.halfSideEquiv M.centre)
  have hχ : (Q.model.negativeEuler : ℤ) = reducedCutComplexity D M.centre + M.cusps := by
    unfold reducedCutComplexity
    rw [←R.genus_eq M.centre,←hDegree,←hCusps]
    change (Q.model.negativeEuler : ℤ) = 2*(Q.model.genus:ℤ)-2+Q.model.boundaries+Q.model.cusps
    have he := Q.model.euler_eq
    omega
  have hArea : (Q.model.surface.area univ).toReal = M.area := by
    change _ = 2*Real.pi*((reducedCutComplexity D M.centre:ℝ)+M.cusps)
    rw [Q.model.gauss_bonnet,ENNReal.toReal_ofReal (by positivity)]
    congr 1
    exact_mod_cast hχ
  change (boundaryLength Q.boundary + β*Q.model.cusps)/(Q.model.surface.area univ).toReal = M.ratio β
  rw [hBoundary,hCusps,hArea]
  rfl

/-- The denominator of the whole-surface competitor is its original
hyperbolic area, and the numerator uses every original cusp. -/
def actualWholeSurfacePenalty (β : ℝ) : ℝ :=
  let Q := A.model g n X
  β*Q.cusps/(Q.surface.area univ).toReal

theorem actual_whole_surface_penalty_eq (β : ℝ) :
    actualWholeSurfacePenalty A X β = wholeSurfacePenalty g n β := by
  let Q := A.model g n X
  have he := Q.euler_eq
  rw [(A.topology g n X).1,(A.topology g n X).2,A.cusped g n X,add_zero] at he
  have hE := congrArg (fun x : ℕ => (x:ℝ)) he
  push_cast at hE
  have hE' : (Q.negativeEuler:ℝ) = 2*(g:ℝ)-2+n := by linarith
  change β*Q.cusps/(Q.surface.area univ).toReal = wholeSurfacePenalty g n β
  rw [(A.topology g n X).2,Q.gauss_bonnet,ENNReal.toReal_ofReal (by positivity),hE']
  rfl

/-- The actual physical penalized Cheeger infimum includes the complete
surface and every properly marked connected region of the original cut. -/
def physicalGeodesicPenaltyInfimum (β : ℝ) : ℝ :=
  sInf ({actualWholeSurfacePenalty A X β} ∪
    Set.range (fun M : MarkedPenaltyCut T X => actualProperCutPenalty A Cuts X β M))

theorem physical_geodesic_penalty_infimum_eq (β : ℝ) :
    physicalGeodesicPenaltyInfimum A Cuts X β = markedGeodesicPenaltyInfimum T β X := by
  simp only [physicalGeodesicPenaltyInfimum,markedGeodesicPenaltyInfimum,
    actual_whole_surface_penalty_eq,actual_proper_cut_penalty_eq]

/-- The original all-sector WP bound concerns the physical area and
geodesic boundary of the same WP sample. -/
theorem actual_physical_geodesic_penalty_probability
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T) :
    ∃ C K u₀ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n →
        ∀ β u : ℝ, 0 < u → u ≤ u₀ → 12*Real.pi*u ≤ β →
          wpProbability G g n {X | physicalGeodesicPenaltyInfimum A Cuts X β ≤ u} ≤
            ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*u^6+u^2/Real.sqrt (n:ℝ))) := by
  simpa only [physical_geodesic_penalty_infimum_eq] using
    (actual_marked_geodesic_penalty_probability T RG MI)

end WP.V5.DenseGeometry
