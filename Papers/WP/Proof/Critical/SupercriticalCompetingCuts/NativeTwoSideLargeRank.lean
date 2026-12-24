import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.NativeTwoSideIntegral
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.LargeRank

/-! The actual one-curve nonseparating source in the large-rank part of
Lemma L.1. The same retained physical waist is used in each singleton cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators
universe u v w z

namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.SourceCuspLabels
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.V5.Local.PositiveCutCount

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)
  (X : G.Moduli g n (fun _ => 0))
local notation "B" => A.model g n X
local notation "l" => chosenAmbientWPLift W₀ g n X
local instance : DiscreteTopology (l).group := source_lift_discrete (B).surface l
local instance : IsCancelSMul (l).group ℍ := source_lift_free (B).surface l

private def nativeDipoleSingleWaist {W : ℝ} (σ : Window B r W) (i : Fin r)
    (L : ℝ) (hL : (B).curves.length (σ.val i) ≤ L) : Window B 1 L :=
  let ι := singletonEdge i
  ⟨σ.val ∘ ι,σ.property.1.comp ι.injective,
    (fun j => σ.property.2.1 (ι j)),
    (fun j k hjk => σ.property.2.2.1 (ι j) (ι k) (ι.injective.ne hjk)),
    (fun _ => hL)⟩

/-- Every original common-boundary waist at rank at least two has a
connected complement on the same actual quotient. -/
theorem native_two_side_single_waist_connected {W : ℝ} (hr : 2 ≤ r) (σ : Window B r W)
    (hD : TwoSide (descriptor B (hc g n X) l (β X) σ))
    (i : Fin r) {L : ℝ} (hL : (B).curves.length (σ.val i) ≤ L) :
    (descriptor B (hc g n X) l (β X) (nativeDipoleSingleWaist A X σ i L hL)).components = 1 := by
  exact twoSide_singleton_components hD hr i
    (MarkedCut.nativeOrderedCutGluing (l).group (nativeTuple B (hc g n X) l σ)
      (nativeTuple_injective B (hc g n X) l σ)
      (nativeTuple_simple B (hc g n X) l σ) (nativeTuple_disjoint B (hc g n X) l σ)
      (source_lift_finite_area (B).surface (hc g n X) l) (β X) (singletonEdge i))

private abbrev NativeNonsepOrbit :=
  {o : T.Orbit g n 1 // (T.cut o).components = 1}

/-- The actual native one-waist nonseparating count, with every closed
primitive class used once. -/
def nativeNonseparatingWindowSum (L : ℝ) : ℝ≥0∞ :=
  ∑ o : NativeNonsepOrbit T (g:=g) (n:=n), nativeTwoSideShapeLengthSum A hc W₀ β (T.cut o.val) L (fun _ => 1) X

private abbrev NativeNonsepWindows (L : ℝ) :=
  {σ : Window B 1 L // (descriptor B (hc g n X) l (β X) σ).components = 1}

theorem native_nonsep_count_eq_card (L : ℝ) :
    nativeNonseparatingWindowSum A hc T W₀ β X L =
      (Fintype.card (NativeNonsepWindows A hc W₀ β X L):ℝ≥0∞) := by
  let Data := Σ o : NativeNonsepOrbit T (g:=g) (n:=n),
    {σ : Window B 1 L // Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o.val))}
  have hI (o : NativeNonsepOrbit T (g:=g) (n:=n)) (σ : Window B 1 L)
      (e : (descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o.val)) :
      (descriptor B (hc g n X) l (β X) σ).components = 1 := by
    simpa only [Fintype.card_fin,o.property] using Fintype.card_congr e.vertexEquiv
  let f : Data → NativeNonsepWindows A hc W₀ β X L :=
    fun x => ⟨x.2.val,hI x.1 x.2.val x.2.property.some⟩
  let eqv : Data ≃ NativeNonsepWindows A hc W₀ β X L := Equiv.ofBijective f (by
    constructor
    · rintro ⟨o,σ⟩ ⟨p,τ⟩ hab
      have hσ : σ.val = τ.val := congrArg Subtype.val hab
      have hO : o = p := by
        apply Subtype.ext
        exact T.cut_classifies _ _ ⟨σ.property.some.symm.trans (hσ ▸ τ.property.some)⟩
      subst p
      exact congrArg (Sigma.mk o) (Subtype.ext hσ)
    · rintro ⟨σ,hσ⟩
      obtain ⟨o,⟨I⟩,_⟩ := exists_unique_catalogue A T hc X (β X) σ
      change (descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o) at I
      have ho : (T.cut o).components = 1 := by
        simpa only [Fintype.card_fin,hσ] using (Fintype.card_congr I.vertexEquiv).symm
      exact ⟨⟨⟨o,ho⟩,⟨σ,⟨I⟩⟩⟩,rfl⟩)
  rw [←Fintype.card_congr eqv]
  change _ = (Fintype.card (Σ o : NativeNonsepOrbit T (g:=g) (n:=n),
    {σ : Window B 1 L // Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o.val))}):ℝ≥0∞)
  rw [nativeNonseparatingWindowSum,Fintype.card_sigma,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro o _
  unfold nativeTwoSideShapeLengthSum
  rw [tsum_fintype,Fintype.card_subtype,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> norm_num

/-- All sufficiently short waists from an actual high-rank common
boundary appear in the original native one-waist nonseparating count. -/
theorem native_large_rank_two_side_nonsep_count (M u : ℝ) (hM : 0 < M) (hu : 0 < u)
    {W : ℝ} (hr : 2 ≤ r) (hRank : (g:ℝ)/2 < r) (σ : Window B r W)
    (hD : TwoSide (descriptor B (hc g n X) l (β X) σ))
    (hLength : (∑i,(B).curves.length (σ.val i)) ≤ Real.pi*(M+2)*u*(g:ℝ)) :
    ENNReal.ofReal ((g:ℝ)/4) ≤ nativeNonseparatingWindowSum A hc T W₀ β X (4*Real.pi*(M+2)*u) := by
  let L : ℝ := 4*Real.pi*(M+2)*u
  have hL : 0 < L := by dsimp only [L]; positivity
  let s := Finset.univ.filter (fun i : Fin r => (B).curves.length (σ.val i) ≤ L)
  have hsum : (∑i,(B).curves.length (σ.val i)) ≤ L*(r:ℝ)/2 := by
    apply hLength.trans
    dsimp only [L]
    nlinarith [mul_lt_mul_of_pos_left hRank (by positivity : 0 < 2*Real.pi*(M+2)*u)]
  let e := primitiveEquiv (B).surface (hc g n X) (B).curves l
  have hpos (i : Fin r) : 0 ≤ (B).curves.length (σ.val i) := by
    rw [←primitiveEquiv_length (B).surface (hc g n X) (B).curves l]
    exact (Classes.length_pos (l).group (e (σ.val i))).le
  have hs : (r:ℝ)/2 ≤ (s.card:ℝ) := half_indices_short _ hpos L hL hsum
  let w (i : ↥s) := nativeDipoleSingleWaist A X σ i.val L (Finset.mem_filter.mp i.property).2
  let F : ↥s → NativeNonsepWindows A hc W₀ β X L := fun i =>
    ⟨w i,native_two_side_single_waist_connected A hc W₀ β X hr σ hD i.val (Finset.mem_filter.mp i.property).2⟩
  have hInj : Function.Injective F := by
    intro a b h
    apply Subtype.ext
    exact σ.property.1 (congrArg (fun z : NativeNonsepWindows A hc W₀ β X L => z.val.val 0) h)
  have hCard : s.card ≤ Fintype.card (NativeNonsepWindows A hc W₀ β X L) := by
    rw [←Fintype.card_coe]
    exact Fintype.card_le_of_injective F hInj
  have hR : (s.card:ℝ) ≤ (Fintype.card (NativeNonsepWindows A hc W₀ β X L):ℝ) := by exact_mod_cast hCard
  change ENNReal.ofReal ((g:ℝ)/4) ≤ nativeNonseparatingWindowSum A hc T W₀ β X L
  rw [native_nonsep_count_eq_card,←ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable (Slices : ClassicalBorderedSlices W₀) (MI : MirzakhaniIntegration G H T)

include Slices MI in
/-- The actual native one-waist count has the original WP expectation,
with its genuine nonseparating draw and its original numerical length law. -/
theorem native_nonsep_window_lintegral_eq (hg : 3 ≤ g)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (L : ℝ) :
    let F (Y : G.Moduli g n (fun _ => 0)) := nativeNonseparatingWindowSum A hc T W₀ β Y L
    Measurable F ∧ (∫⁻ Y, F Y ∂wpProbability G g n) =
      ∫⁻ Y, primitiveNonseparatingWindowSum T Y L ∂wpProbability G g n := by
  intro F
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := fun h => by have h' := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have h' := congrArg Prod.fst h; omega
  let t := pantsWindowTest (fun _ : Fin 1 => Icc 0 L)
  have ht : Measurable t := pantsWindowTest_measurable _ (fun _ => measurableSet_Icc)
  let B₀ (o : NativeNonsepOrbit T (g:=g) (n:=n)) :=
    nativeTwoSideShapeLengthSum A hc W₀ β (T.cut o.val) L (fun _ => 1)
  have hO (o : NativeNonsepOrbit T (g:=g) (n:=n)) : Measurable (B₀ o) ∧
      (∫⁻ Y, B₀ o Y ∂wpProbability G g n) = ∫⁻ Y, T.orbitSum o.val t Y ∂wpProbability G g n := by
    have h := WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hc W₀ Slices β hs
      hLabels h11 h20 1 (T.cut o.val) (T.cut_stable o.val) (T.cut_connected o.val)
      (T.cut_euler o.val) L (fun _ => 1) measurable_const
    change Measurable (B₀ o) ∧ (∫⁻ Y, B₀ o Y ∂G.wpMeasure g n (fun _ => 0)) = _ at h
    refine ⟨h.1,?_⟩
    simp only [wpProbability,lintegral_smul_measure,smul_eq_mul]
    congr 1
    change (∫⁻ Y, B₀ o Y ∂G.wpMeasure g n (fun _ => 0)) = _
    rw [h.2,MI.orbit_integral o.val hs h11 h20 t ht]
    congr 1
    simpa only [t,one_mul,cutLengthTest_eq_pantsWindowTest,mul_assoc] using
      positive_box_kernel_eq 1 L (fun x => ENNReal.ofReal ((T.cut o.val).volumeProduct G x))
  refine ⟨Finset.measurable_sum _ (fun o _ => (hO o).1),?_⟩
  change (∫⁻ Y, ∑ o, B₀ o Y ∂wpProbability G g n) =
    ∫⁻ Y, ∑ o : NativeNonsepOrbit T (g:=g) (n:=n), T.orbitSum o.val t Y ∂wpProbability G g n
  rw [lintegral_finsetSum _ (fun o _ => (hO o).1),lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val t ht)]
  exact Finset.sum_congr rfl (fun o _ => (hO o).2)

/-- The original high-rank event on the actual native cut of a sampled
surface. Both components meet every new geodesic boundary. -/
def nativeLargeTwoSideEvent (M u : ℝ) : Set (G.Moduli g n (fun _ => 0)) :=
  {Y | ∃ r : ℕ, 2 ≤ r ∧ (g:ℝ)/2 < r ∧ ∃ W : ℝ,
    ∃ σ : Window (A.model g n Y) r W,
      TwoSide (descriptor (A.model g n Y) (hc g n Y)
        (chosenAmbientWPLift W₀ g n Y) (β Y) σ) ∧
      (∑ i, (A.model g n Y).curves.length (σ.val i)) ≤ Real.pi*(M+2)*u*(g:ℝ)}

include Slices MI in
/-- The high-rank part of L.1 has its original O_M(u²/g) bound directly on
the native physical cut. The two volume assumptions are the proved
uniform nonseparating volume ratio at the original genera. -/
theorem native_large_two_side_probability_bound (hg : 3 ≤ g)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (hVolume : 0 < volumeModel P g n)
    (hRatio : volumeModel P (g-1) (n+2)/volumeModel P g n ≤ 2)
    (M : ℝ) (hM : 0 < M) (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
    let A₀ := 4*Real.pi*(M+2)
    wpProbability G g n (nativeLargeTwoSideEvent A hc W₀ β M u) ≤
      ENNReal.ofReal ((4*Real.exp A₀*A₀^2)*u^2/(g:ℝ)) := by
  intro A₀
  let L := A₀*u
  have hL : 0 < L := mul_pos (by dsimp only [A₀]; positivity) hu.1
  have hg₀ : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  let C (Y : G.Moduli g n (fun _ => 0)) := nativeNonseparatingWindowSum A hc T W₀ β Y L
  have hLaw := native_nonsep_window_lintegral_eq A hc T W₀ β Slices MI hg hLabels L
  have hMean : (∫⁻ Y, C Y ∂wpProbability G g n) ≤ ENNReal.ofReal (Real.exp L*L^2) := by
    change (∫⁻ Y, nativeNonseparatingWindowSum A hc T W₀ β Y L ∂wpProbability G g n) ≤ _
    rw [hLaw.2]
    apply (primitiveNonseparating_probability_lintegral_upper T MI hg L hL.le hVolume).trans
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left hRatio
      (mul_nonneg (Real.exp_pos L).le (sq_nonneg L))
    nlinarith
  have hProb : wpProbability G g n (nativeLargeTwoSideEvent A hc W₀ β M u) ≤
      ∫⁻ Y, ENNReal.ofReal (4/(g:ℝ))*C Y ∂wpProbability G g n := by
    apply meas_le_lintegral₀ (measurable_const.aemeasurable.mul hLaw.1.aemeasurable)
    intro Y hY
    obtain ⟨r,hr,hRank,W,σ,hD,hLength⟩ := hY
    have hCount : ENNReal.ofReal ((g:ℝ)/4) ≤ C Y :=
      native_large_rank_two_side_nonsep_count A hc T W₀ β Y M u hM hu.1 hr hRank σ hD hLength
    calc
      _ = ENNReal.ofReal (4/(g:ℝ))*ENNReal.ofReal ((g:ℝ)/4) := by
        rw [←ENNReal.ofReal_mul (by positivity),show (4/(g:ℝ))*((g:ℝ)/4)=1 by field_simp]
        simp
      _ ≤ _ := mul_le_mul' le_rfl hCount
  apply hProb.trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hMean).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hLA : L ≤ A₀ := by dsimp only [L]; nlinarith [hu.2,show 0 ≤ A₀ by dsimp only [A₀]; positivity]
  calc
    (4/(g:ℝ))*(Real.exp L*L^2) ≤ (4/(g:ℝ))*(Real.exp A₀*L^2) := by gcongr
    _ = _ := by dsimp only [L]; ring

include Slices MI in
/-- The original large-r estimate holds uniformly over the entire native
cut family and every cusp count once the genus is sufficiently large. -/
theorem native_large_two_side_probability_uniform (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, 3 ≤ g₀ ∧
      ∀ g n : ℕ, g₀ ≤ g →
      ∀ (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃
        ParabolicCuspClass (chosenAmbientWPLift W₀ g n Y).group),
      (∀ hs : WP.Stable g n, SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β hs) →
      ∀ u ∈ Ioc (0:ℝ) 1, wpProbability G g n (nativeLargeTwoSideEvent A hc W₀ β M u) ≤
        ENNReal.ofReal (C*u^2/(g:ℝ)) := by
  obtain ⟨N,hN⟩ := primitive_nonseparating_volume_ratio_bound P
  let A₀ := 4*Real.pi*(M+2)
  let C := 4*Real.exp A₀*A₀^2
  have hC : 0 < C := by dsimp only [C,A₀]; positivity
  refine ⟨C,hC,max 3 N,le_max_left _ _,?_⟩
  intro g n hg β hβ u hu
  obtain ⟨hVolume,hRatio⟩ := hN g ((le_max_right _ _).trans hg) n
  exact native_large_two_side_probability_bound A hc T W₀ β Slices MI
    ((le_max_left _ _).trans hg) (hβ _) hVolume hRatio M hM u hu

end WP.V5.CompetingCuts
