import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.Complete
import Papers.WP.Proof.External.ShortActualCutRealizationGeometry

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.External.ShortFillingGeometry
open WP.External.HyperbolicPacking WP.External.ShortActualCutRealizationGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- The original length/min(ACTUAL intrinsic side areas) event, for all
nonempty common-boundary multicurves except one planar waist. -/
def actualTwoSideCompetingEvent (g n:ℕ) (u:ℝ) : Set (G.Moduli g n (fun _=>0)) :=
  {X | ∃r:ℕ,∃hr:0<r,∃o:TwoSideOrbit T g n r,
    ¬(r=1 ∧ (twoSideAllocation T hr o).1.val=0) ∧
    ∃f:Fin r→H.Primitive g n X,∃hf:T.orbitMem o.val X f,
    ∃C:CutComponentRealization A T o.val X f hf,
      (∑e,H.length (f e)) /
        min (((C.piece ((orderedOrbitRealization T hr o).vertices.symm 0)).model.surface.area univ).toReal)
          (((C.piece ((orderedOrbitRealization T hr o).vertices.symm 1)).model.surface.area univ).toReal) ≤ u}

lemma actual_twoSide_event_subset {g n:ℕ} {u:ℝ} :
    actualTwoSideCompetingEvent A T g n u ⊆ twoSideCompetingEvent T g n u := by
  intro X hX
  obtain ⟨r,hr,o,hNot,f,hf,C,hRatio⟩:=hX
  rw [original_side_area T hr o C 0,original_side_area T hr o C 1] at hRatio
  have h0:0<(orbitSideComplexity T hr o 0:ℝ):=by exact_mod_cast orbit_side_complexity_pos T hr o 0
  have h1:0<(orbitSideComplexity T hr o 1:ℝ):=by exact_mod_cast orbit_side_complexity_pos T hr o 1
  have hDen:0 < min (2*Real.pi*(orbitSideComplexity T hr o 0:ℝ))
      (2*Real.pi*(orbitSideComplexity T hr o 1:ℝ)):=lt_min (by positivity) (by positivity)
  refine ⟨r,hr,o,hNot,f,hf,?_⟩
  have h:=(div_le_iff₀ hDen).mp hRatio
  have he : min (2*Real.pi*(orbitSideComplexity T hr o 0:ℝ))
      (2*Real.pi*(orbitSideComplexity T hr o 1:ℝ))=
      2*Real.pi*min (orbitSideComplexity T hr o 0:ℝ) (orbitSideComplexity T hr o 1:ℝ) := by
    exact (mul_min_of_nonneg _ _ (by positivity)).symm
  rw [he] at h
  nlinarith

/-- A normal actual-cut creator supplies the SAME intrinsic pieces for every
physical tuple. Thus the area event equals the graph expression; it is not
made small by selecting a special family of cut realizations. -/
lemma actual_twoSide_event_eq
    {hcomplete:∀g n X,(A.model g n X).surface.domain=univ}
    (Cuts:ActualCutRealizationData A T hcomplete) (g n:ℕ) (u:ℝ) :
    actualTwoSideCompetingEvent A T g n u=twoSideCompetingEvent T g n u := by
  apply Set.Subset.antisymm (actual_twoSide_event_subset A T)
  intro X hX
  obtain ⟨r,hr,o,hNot,f,hf,hLen⟩:=hX
  let C:=Cuts.cut o.val X f hf
  refine ⟨r,hr,o,hNot,f,hf,C,?_⟩
  rw [original_side_area T hr o C 0,original_side_area T hr o C 1]
  have h0:0<(orbitSideComplexity T hr o 0:ℝ):=by exact_mod_cast orbit_side_complexity_pos T hr o 0
  have h1:0<(orbitSideComplexity T hr o 1:ℝ):=by exact_mod_cast orbit_side_complexity_pos T hr o 1
  apply (div_le_iff₀ (lt_min (by positivity) (by positivity))).mpr
  rw [←mul_min_of_nonneg _ _ (show 0≤2*Real.pi by positivity)]
  nlinarith

/-- The SAME original source and actual cut areas; all constants precede
g,n,u and all cut ranks/types. No new statistical or geometric-bound field. -/
theorem original_actual_twoSide_competing_cuts (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (M:ℝ) (hM:0<M) :
    ∃u₀ C:ℝ,0<u₀ ∧ 0<C ∧ ∃g₀ n₀:ℕ,3≤g₀ ∧ 2≤n₀ ∧
      ∀g n:ℕ,g₀≤g → n₀≤n → (n:ℝ)≤M*(g:ℝ) → ∀u∈Ioc (0:ℝ) u₀,
        wpProbability G g n (actualTwoSideCompetingEvent A T g n u) ≤
          ENNReal.ofReal (C*(u^4+u^2/(g:ℝ))) := by
  obtain ⟨u₀,C,hu,hC,g₀,n₀,hg,hn,h⟩:=original_twoSide_competing_cuts T MI RG M hM
  exact ⟨u₀,C,hu,hC,g₀,n₀,hg,hn,fun g n hgp hnp hng u hu =>
    (measure_mono (actual_twoSide_event_subset A T)).trans (h g n hgp hnp hng u hu)⟩

end WP.V5.CompetingCuts
