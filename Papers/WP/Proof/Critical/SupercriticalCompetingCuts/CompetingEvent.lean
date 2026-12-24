import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.AllSourceRanks
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PhysicalAreas
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.LargeRank

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- Every rank and both actual cut sides are kept. ONLY the single planar
waist is excluded. TwoSide explicitly means common boundary, with no loops. -/
def twoSideCompetingEvent (g n : ℕ) (u : ℝ) : Set (G.Moduli g n (fun _=>0)) :=
  {X | ∃r:ℕ,∃hr:0<r,∃o:TwoSideOrbit T g n r,
    ¬(r=1 ∧ (twoSideAllocation T hr o).1.val=0) ∧
    ∃f:Fin r→H.Primitive g n X,T.orbitMem o.val X f ∧
      (∑e,H.length (f e)) ≤ 2*Real.pi*u*
        min (orbitSideComplexity T hr o 0:ℝ) (orbitSideComplexity T hr o 1:ℝ)}

lemma twoSide_competing_event_split {g n : ℕ} (hg:3≤g) (M u:ℝ)
    (hng:(n:ℝ)≤M*(g:ℝ)) (hu:0≤u) :
    twoSideCompetingEvent T g n u ⊆
      (allPositiveSourceEvent T g n u ∪ allSmallPlanarSourceEvent T g n u) ∪
        largeTwoSideEvent T g n M u := by
  intro X hX
  obtain ⟨r,hr,o,hNot,f,hf,hLen⟩:=hX
  have he:=orderedOrbit_euler T hr o
  have hrBound:r≤g+1:=by omega
  have hFirst : (∑e,H.length (f e)) ≤2*Real.pi*u*orbitFirstComplexity T hr o := by
    apply hLen.trans
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  by_cases hi:1≤(twoSideAllocation T hr o).1.val
  · apply Or.inl;apply Or.inl
    cases r with
    | zero => omega
    | succ t => exact ⟨⟨t,by omega⟩,o,hi,f,hf,hFirst⟩
  · have hi0:(twoSideAllocation T hr o).1.val=0:=by omega
    have hr2:2≤r:=by by_contra h;apply hNot;exact ⟨by omega,hi0⟩
    by_cases hsmall:2*r≤g
    · apply Or.inl;apply Or.inr
      exact ⟨⟨r,by omega⟩,hr2,hsmall,o,hi0,f,hf,hFirst⟩
    · apply Or.inr
      have hRank:(g:ℝ)/2<r:=by
        have hR:(g:ℝ)<2*(r:ℝ):=by exact_mod_cast (show g<2*r by omega)
        linarith
      have hsum:=orbit_side_complexity_sum T hr o
      have heuler : orbitSideComplexity T hr o 0+orbitSideComplexity T hr o 1+2=2*g+n := by
        rw [hsum];unfold complexity;omega
      have heR : (orbitSideComplexity T hr o 0:ℝ)+(orbitSideComplexity T hr o 1:ℝ)+2=
          2*(g:ℝ)+(n:ℝ) := by exact_mod_cast heuler
      have hmin0:=min_le_left (orbitSideComplexity T hr o 0:ℝ) (orbitSideComplexity T hr o 1:ℝ)
      have hmin1:=min_le_right (orbitSideComplexity T hr o 0:ℝ) (orbitSideComplexity T hr o 1:ℝ)
      have hBudget : 2*min (orbitSideComplexity T hr o 0:ℝ)
          (orbitSideComplexity T hr o 1:ℝ) ≤ (M+2)*(g:ℝ) := by nlinarith
      refine ⟨r,hr2,hRank,o.val,o.property,f,hf,hLen.trans ?_⟩
      have h:=mul_le_mul_of_nonneg_left hBudget (show 0≤Real.pi*u by positivity)
      nlinarith

end WP.V5.CompetingCuts
