import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.CompetingEvent

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- ALL ranks, individually labelled cusp distributions and side genera on
the SAME actual WP source. This is the exact COMMON-BOUNDARY (dipole) clause,
not the broader two-components-with-loops interpretation of the paper. -/
theorem original_twoSide_competing_cuts (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (M:ℝ) (hM:0<M) :
    ∃u₀ C:ℝ,0<u₀ ∧ 0<C ∧ ∃g₀ n₀:ℕ,3≤g₀ ∧ 2≤n₀ ∧
      ∀g n:ℕ,g₀≤g → n₀≤n → (n:ℝ)≤M*(g:ℝ) → ∀u∈Ioc (0:ℝ) u₀,
        wpProbability G g n (twoSideCompetingEvent T g n u) ≤
          ENNReal.ofReal (C*(u^4+u^2/(g:ℝ))) := by
  obtain ⟨Cp,up,hCp,hup,_hup1,gp,np,_hgp,_hnp,hP⟩:=
    all_positive_genus_integrals_uniform P M hM
  obtain ⟨Cs,us,hCs,hus,_hus1,gs,ns,_hgs,_hns,hS⟩:=
    all_small_planar_integrals_uniform P M hM
  obtain ⟨Cl,hCl,gl,_hgl,hL⟩:=large_twoSide_probability_uniform T MI RG M hM
  let u₀:ℝ:=min up (min us 1)
  let C:ℝ:=Cp+Cs+Cl
  refine ⟨u₀,C,lt_min hup (lt_min hus (by norm_num)),by dsimp [C];positivity,
    max 3 (max gp (max gs gl)),max 2 (max np ns),le_max_left _ _,le_max_left _ _,?_⟩
  intro g n hg hn hng u hu
  have hg3:3≤g:=(le_max_left _ _).trans hg
  have hn2:2≤n:=(le_max_left _ _).trans hn
  have hgp:gp≤g:=(le_trans (le_max_left _ _) (le_max_right _ _)).trans hg
  have hgs:gs≤g:=(le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))).trans hg
  have hgl:gl≤g:=(le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))).trans hg
  have hnp:np≤n:=(le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
  have hns:ns≤n:=(le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
  have hup':u≤up:=hu.2.trans (min_le_left _ _)
  have hus':u≤us:=hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu1:u≤1:=hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpos:wpProbability G g n (allPositiveSourceEvent T g n u) ≤
      ENNReal.ofReal (Cp*u^2/(g:ℝ)) :=
    (all_positive_source_bound T MI RG hg3 (by omega) u hu.1.le).trans
      (ENNReal.ofReal_le_ofReal (hP g n hgp hnp hng u ⟨hu.1.le,hup'⟩ (g+1)))
  have hplan:wpProbability G g n (allSmallPlanarSourceEvent T g n u) ≤
      ENNReal.ofReal (Cs*u^4) :=
    (all_small_planar_source_bound T MI RG hg3 (by omega) u hu.1.le).trans
      (ENNReal.ofReal_le_ofReal (hS g n hgs hns hng u ⟨hu.1.le,hus'⟩))
  have hlarge:=hL g hgl n u ⟨hu.1,hu1⟩
  have hgR:0<(g:ℝ):=by exact_mod_cast (show 0<g by omega)
  calc
    _ ≤ wpProbability G g n ((allPositiveSourceEvent T g n u ∪ allSmallPlanarSourceEvent T g n u) ∪
        largeTwoSideEvent T g n M u) :=
      measure_mono (twoSide_competing_event_split T hg3 M u hng hu.1.le)
    _ ≤ (wpProbability G g n (allPositiveSourceEvent T g n u)+
        wpProbability G g n (allSmallPlanarSourceEvent T g n u))+
          wpProbability G g n (largeTwoSideEvent T g n M u) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ (ENNReal.ofReal (Cp*u^2/(g:ℝ))+ENNReal.ofReal (Cs*u^4))+
        ENNReal.ofReal (Cl*u^2/(g:ℝ)) := add_le_add (add_le_add hpos hplan) hlarge
    _ = ENNReal.ofReal (Cp*u^2/(g:ℝ)+Cs*u^4+Cl*u^2/(g:ℝ)) := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),
        ←ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      dsimp [C]
      have hu4:0≤u^4:=by positivity
      have hu2:0≤u^2/(g:ℝ):=by positivity
      have h1:=mul_nonneg hCp.le hu4
      have h2:=mul_nonneg hCl.le hu4
      have h3:=mul_nonneg hCs.le hu2
      calc
        _ = (Cp+Cl)*(u^2/(g:ℝ))+Cs*u^4 := by ring
        _ ≤ _ := by nlinarith

end WP.V5.CompetingCuts
