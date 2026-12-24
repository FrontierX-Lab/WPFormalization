import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarRecognition.Recognition
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Occurrence
import Papers.WP.Proof.External.CollarGeometry

/-! Source original short nested planar curves are genuinely counted by the
actual path event. The path marking and cusp dictionary are internally proved,
not added as a normal source field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.NestedPlanarRecognition
open WP.External WP.RandomGeometry WP.Critical WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.DenseGeometry Set Filter MeasureTheory
open scoped Classical ENNReal Topology
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    (C:CollarGeometry G H T){g n:ℕ}

lemma physical_score_length_bound (Q R ell:ℝ)(k:ℕ)(hQ:0<Q)(hk:2≤k)
    (hscore:Real.sqrt Q*ell/((k:ℝ)-1)≤R):ell≤R*((k:ℝ)-1)/Real.sqrt Q:=by
  have hkR:0<(k:ℝ)-1:=by
    have hh:(2:ℝ)≤k:=by exact_mod_cast hk
    linarith
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hQ)).mpr
  have hh:Real.sqrt Q*ell≤R*((k:ℝ)-1):=(div_le_iff₀ hkR).mp hscore
  simpa only [mul_comm ell] using hh

include C in
/-- Every actual short properly nested planar pair gives the constructed
bad event. All incidence/genus/cusp data and the complete ordered path F are
supplied internally from the SAME T.orbit partition and planarSide dictionary. -/
theorem actual_nested_short_pair_mem_event (hg:17≤g)
    (X:G.Moduli g n (fun _=>0))(outer inner:H.Primitive g n X)
    (S0 S1:Finset (Fin n))(hs0:H.planarSide outer=some S0)(hs1:H.planarSide inner=some S1)
    (hproper:S1⊂S0)(R delta:ℝ)(hdelta:delta<2*Real.arsinh 1)
    (hL0:H.length outer≤delta)(hL1:H.length inner≤delta)
    (hQ:0<primitivePlanarEffectiveScale g n)
    (hscore:Real.sqrt (primitivePlanarEffectiveScale g n)*H.length inner/((S1.card:ℝ)-1)≤R ∨
      Real.sqrt (primitivePlanarEffectiveScale g n)*H.length outer/((S0.card:ℝ)-1)≤R):
    X∈nestedPathEvent T R delta:=by
  have hne:outer≠inner:=by
    intro he
    rw [he,hs1] at hs0
    exact (ne_of_lt hproper) (Option.some.inj hs0)
  let gamma:Fin 2→H.Primitive g n X:=![outer,inner]
  have hi:Function.Injective gamma:=by
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp_all [gamma]
  have hs:∀i,H.simple (gamma i):=by
    intro i
    fin_cases i
    · exact H.planar_simple outer S0 hs0
    · exact H.planar_simple inner S1 hs1
  have hL:∀i,H.length (gamma i)≤delta:=by
    intro i
    fin_cases i
    · exact hL0
    · exact hL1
  have hd:∀i j,i≠j→T.disjoint (gamma i) (gamma j):=by
    intro i j hij
    exact C.shortSimple_disjoint _ _ (hi.ne hij) (hs i) (hs j) ((hL i).trans_lt hdelta) ((hL j).trans_lt hdelta)
  obtain ⟨o,ho,_⟩:=T.orbit_partition X gamma hi hs hd
  have hp0:(T.cut o).PlanarSide 0 S0:=(T.planarSide_iff o X gamma ho (by omega) 0 S0).mp hs0
  have hp1:(T.cut o).PlanarSide 1 S1:=(T.planarSide_iff o X gamma ho (by omega) 1 S1).mp hs1
  have hc1:2≤S1.card:=H.planar_stable inner S1 hs1
  have hc0:2≤S0.card:=H.planar_stable outer S0 hs0
  have hSn:S1.Nonempty:=Finset.card_pos.mp (by omega)
  obtain ⟨F,hr,hinner,houter⟩:=nested_planar_cut_realization (T.cut o) (by omega)
    (T.cut_connected o) (T.cut_euler o) S0 S1 hp0 hp1 hproper hSn
  apply actual_path_pair_mem_event T hg X o F hr gamma ho R delta
    (fun i=>⟨(H.length_pos _).le,hL i⟩)
  rcases hscore with hs1|hs0
  · left
    rw [hinner]
    exact physical_score_length_bound _ R _ S1.card hQ hc1 hs1
  · right
    have hh:(cutCuspHistogram F.cusps 1:ℝ)+(cutCuspHistogram F.cusps 2:ℝ)=(S0.card:ℝ):=by exact_mod_cast houter
    rw [hh]
    exact physical_score_length_bound _ R _ S0.card hQ hc0 hs0

include C in
/-- Source statistical nested-pair exclusion. ONE actual WP-measurable event
has probability tending to zero and excludes EVERY original delta-short
properly nested pair with either literal sqrt(Q)-score <=R. No path, class,
count, event, probability or isolation conclusion remains an input. -/
theorem original_short_nested_pair_measurable_exclusion
    (MI:MirzakhaniIntegration G H T)(M:ℝ)(hM:0<M)(nseq:ℕ→ℕ)
    (hn:Tendsto (fun g:ℕ=>(nseq g:ℝ)/Real.sqrt g) atTop atTop)
    (hden:∀ᶠg in atTop,(nseq g:ℝ)≤M*(g:ℝ))
    (R delta:ℕ→ℝ)(hR:∀ᶠg in atTop,0≤R g)(hd:∀ᶠg in atTop,0≤delta g)
    (hdlim:Tendsto delta atTop (𝓝 0))(hprod:Tendsto (fun g=>R g*delta g) atTop (𝓝 0)):
    ∃E:(g:ℕ)→Set (G.Moduli g (nseq g) (fun _=>0)),
      (∀g,MeasurableSet (E g)) ∧ Tendsto (fun g=>wpProbability G g (nseq g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠg:ℕ in atTop,∀X:G.Moduli g (nseq g) (fun _=>0),X∉E g→
        ∀outer inner:H.Primitive g (nseq g) X,∀S0 S1:Finset (Fin (nseq g)),
          H.planarSide outer=some S0→H.planarSide inner=some S1→S1⊂S0→
          H.length outer≤delta g→H.length inner≤delta g→
          ¬(Real.sqrt (primitivePlanarEffectiveScale g (nseq g))*H.length inner/((S1.card:ℝ)-1)≤R g ∨
            Real.sqrt (primitivePlanarEffectiveScale g (nseq g))*H.length outer/((S0.card:ℝ)-1)≤R g):=by
  obtain ⟨hmeas,hprob⟩:=original_nested_path_probability_tendsto_zero T MI M hM nseq hn hden R delta hR hd hdlim hprod
  refine ⟨fun g=>nestedPathEvent T (R g) (delta g),hmeas,hprob,?_⟩
  have hcol:0<2*Real.arsinh 1:=mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by norm_num))
  have hQ:=primitive_planar_scale_tendsto_atTop nseq hn
  filter_upwards [eventually_ge_atTop (17:ℕ),hQ.eventually_gt_atTop 0,
    hdlim.eventually (gt_mem_nhds hcol)] with g hg hQg hsmall
  intro X hX outer inner S0 S1 hs0 hs1 hproper hL0 hL1 hscore
  exact hX (actual_nested_short_pair_mem_event T C hg X outer inner S0 S1 hs0 hs1 hproper
    (R g) (delta g) hsmall hL0 hL1 hQg hscore)

end WP.V5.Stage1.NestedPlanarRecognition
