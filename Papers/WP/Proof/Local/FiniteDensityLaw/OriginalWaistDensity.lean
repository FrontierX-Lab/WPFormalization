import Papers.WP.Proof.Local.FiniteDensityLaw.W10
import Papers.WP.Proof.Local.AnnularSecondMoment.OriginalLeading
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.OriginalWaistRates
import Papers.WP.Proof.RandomGeometry.PrimitiveOneEdgeClassification

/-! The original W.10 mean on the physical one-waist windows, using
the planar side of the native cut descriptor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.AnnularMean WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Local.ParabolicMean
open WP.V5.Local.AnnularVariance WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.RawFibre

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n : ℕ} (hs : WP.Stable g n)

/-- The leading separating one-waist cut is detected by its actual planar
side in the cut descriptor. -/
def PlanarWaistCut (D : MulticurveCutData n 1) : Prop :=
  ∃ S : Finset (Fin n), D.PlanarSide 0 S

private theorem planarWaistCut_iso {D E : MulticurveCutData n 1} (e : D.Isomorphism E) :
    PlanarWaistCut D ↔ PlanarWaistCut E := by
  unfold PlanarWaistCut
  exact exists_congr (e.planarSide 0)

/-- The actual planar-waist contribution inserted in the original W.8. -/
def originalPlanarWaistSum {M : Type*} [AddCommMonoid M] (R : ℝ) (f : ℝ → M) :
    G.Moduli g n (fun _ => 0) → M :=
  actualWaistClassSum A hc W0 hs PlanarWaistCut R f

/-- Every one-waist term in (W.8) is assigned exactly once to its actual
planar, nonseparating or two-positive-genus cut stratum. -/
theorem original_waist_planar_nonleading_partition {M : Type*} [AddCommMonoid M]
    (R : ℝ) (f : ℝ → M) (X : G.Moduli g n (fun _ => 0)) :
    actualSimpleSum (A.model g n X) R f =
      originalPlanarWaistSum A hc W0 hs R f X +
      actualWaistClassSum A hc W0 hs (fun D => D.components = 1) R f X +
      actualWaistClassSum A hc W0 hs (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) R f X := by
  let B := A.model g n X
  have hSum : actualSimpleSum B R f =
      ∑ σ : Window B 1 R, f (B.curves.length (σ.val 0)) := by
    calc
      _ = ∑ γ : {γ : B.curves.Primitive // γ ∈ actualSimpleFamily B R}, f (B.curves.length γ.val) := by
        unfold actualSimpleSum
        exact Finset.sum_subtype (actualSimpleFamily B R) (fun _ => Iff.rfl)
          (fun γ => f (B.curves.length γ))
      _ = _ := ((oneWindowEquiv B R).sum_comp (fun γ => f (B.curves.length γ.val))).symm
  rw [hSum]
  unfold originalPlanarWaistSum actualWaistClassSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  let l := chosenSourceLift B.surface
  let β := sourceCuspEquiv W0 g n hs X
  let D := descriptor B (hc g n X) l β σ
  have hConn : D.ConnectedWithin Finset.univ := descriptor_connected B (hc g n X) l β σ
  let value : M := f (B.curves.length (σ.val 0))
  change value = (if PlanarWaistCut D then value else 0) +
    @ite M (D.components = 1) (Classical.propDecidable _) value 0 +
    @ite M (D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) (Classical.propDecidable _) value 0
  by_cases hP : PlanarWaistCut D
  · have hSide := hP
    obtain ⟨S,U,hU,hGen,_⟩ := hSide
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    have hUpos := Finset.card_pos.mpr hU.1
    have hUcomp := Finset.card_pos.mpr hU.2.1
    simp only [Finset.card_univ,Fintype.card_fin] at hcard
    have hLoop : D.components ≠ 1 := by omega
    have hSplit : ¬ (D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) := by
      rintro ⟨_,hs⟩
      have hbound : U.card ≤ ∑ c ∈ U, D.genus c := by
        simpa using Finset.sum_le_sum (fun c (_ : c ∈ U) => hs c)
      unfold MulticurveCutData.SideGenus at hGen
      omega
    simp only [hP,hLoop,hSplit,ite_true,ite_false,add_zero]
  · rcases OneEdgeCut.components_one_or_two D hConn with h₁|h₂
    · simp [hP,h₁]
    · have hSplit : ∀ c, 1 ≤ D.genus c := by
        intro c
        by_contra h
        have hz : D.genus c = 0 := by omega
        exact hP ⟨_,OneEdgeCut.genus_zero_planarSide D hConn h₂ c hz⟩
      simp [hP,h₂,hSplit]

private def planarWaistOrbitEquiv (hg : 1 ≤ g) :
    (Σ k : Fin (n+1), GeneralPlanarStarOrbit T g n 1 (fun _ => k.val)) ≃
      {o : T.Orbit g n 1 // PlanarWaistCut (T.cut o)} := by
  let E (p : Σ k : Fin (n+1), GeneralPlanarStarOrbit T g n 1 (fun _ => k.val)) :
      {o : T.Orbit g n 1 // PlanarWaistCut (T.cut o)} :=
    ⟨p.2.val, by
      obtain ⟨S,hS,_⟩ := generalPlanarStarOrbit_typed T g n 1 (fun _ => p.1.val) p.2 0
      exact ⟨S,hS⟩⟩
  apply Equiv.ofBijective E
  constructor
  · rintro ⟨k,o⟩ ⟨l,p⟩ he
    have hv : o.val = p.val := congrArg Subtype.val he
    have hIso : (T.cut o.val).Isomorphism (T.cut p.val) :=
      hv ▸ MulticurveCutData.Isomorphism.refl (T.cut o.val)
    have hCounts : (fun _ : Fin 1 => k.val) = (fun _ => l.val) :=
      ordered_star_cut_cusp_counts_eq (by omega)
        ((generalPlanarOrbitLabelIso T o).trans (hIso.trans (generalPlanarOrbitLabelIso T p).symm))
    have hk : k = l := Fin.ext (congrFun hCounts 0)
    subst l
    exact congrArg (Sigma.mk k) (Subtype.ext hv)
  · intro o
    obtain ⟨S,hS⟩ := o.property
    have hCount : S.card ≤ n := by
      simpa only [Fintype.card_fin] using (Finset.card_le_univ S)
    let k : Fin (n+1) := ⟨S.card, Nat.lt_succ_of_le hCount⟩
    let v : GeneralPlanarOrbit T g n 1 (fun _ => k.val) :=
      ⟨o.val, fun i => ⟨S, by simpa only [Fin.eq_zero i] using hS, rfl⟩⟩
    obtain ⟨p,hp⟩ := generalPlanar_single_star_surjective H T hg (fun _ => k.val) v
    refine ⟨⟨k,p⟩, Subtype.ext ?_⟩
    change p.val = o.val
    exact congrArg (fun q : GeneralPlanarOrbit T g n 1 (fun _ => k.val) => q.val) hp

include MI S0 in
/-- The exact numerical planar-waist law applies to the native descriptor
on the same original curve windows. Each planar cusp size enters once. -/
theorem original_planar_waist_nn_mean (hg : 1 ≤ g)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (R : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (originalPlanarWaistSum A hc W0 hs R f) ∧
      (∫⁻ X, originalPlanarWaistSum A hc W0 hs R f X ∂wpProbability G g n) =
        ∫⁻ X, planarSum H X R f ∂wpProbability G g n := by
  obtain ⟨hm,hLaw⟩ := actualWaistClassSum_nn_mean A hc T MI W0 S0 hs
    PlanarWaistCut (@planarWaistCut_iso n) h11 h20 R f hf
  refine ⟨hm,hLaw.trans (lintegral_congr fun X => ?_)⟩
  rw [planarSum_eq_sum]
  let E := planarWaistOrbitEquiv T (g:=g) (n:=n) hg
  calc
    _ = ∑ o : Σ k : Fin (n+1), GeneralPlanarStarOrbit T g n 1 (fun _ => k.val),
          T.orbitSum o.2.val (lengthTest R f) X := (E.sum_comp _).symm
    _ = ∑ k : Fin (n+1), typeSum H X k.val R f := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [typeSum_eq_star H T hg, generalPlanarStarWindowSum, tsum_fintype]
    _ = _ := Fin.sum_univ_eq_sum_range (fun k => typeSum H X k R f) (n+1)

include MI S0 in
private theorem original_planar_waist_nonnegative_mean (hg : 3 ≤ g) (R : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ L, 0 ≤ f L)
    (C : ℝ) (hC : ∀ L ∈ Icc 0 R, |f L| ≤ C) :
    Integrable (originalPlanarWaistSum A hc W0 hs R f) (wpProbability G g n) ∧
      (∫ X, originalPlanarWaistSum A hc W0 hs R f X ∂wpProbability G g n) =
        ∫ X, planarSum H X R f ∂wpProbability G g n := by
  have h11 : (g,n) ≠ (1,1) := fun h => by have he := (Prod.mk.inj h).1; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have he := (Prod.mk.inj h).1; omega
  have h := original_planar_waist_nn_mean A hc T MI W0 S0 hs (by omega)
    h11 h20 R (fun L => ENNReal.ofReal (f L)) hf.ennreal_ofReal
  let F := originalPlanarWaistSum A hc W0 hs R f
  let G₀ (X : G.Moduli g n (fun _ => 0)) := planarSum H X R f
  have hF (X : G.Moduli g n (fun _ => 0)) : 0 ≤ F X := by
    unfold F originalPlanarWaistSum actualWaistClassSum
    exact Finset.sum_nonneg (fun _ _ => by split_ifs; exact hf₀ _; exact le_rfl)
  have hG₀ (X : G.Moduli g n (fun _ => 0)) : 0 ≤ G₀ X :=
    Finset.sum_nonneg (fun _ _ => hf₀ _)
  have hN (X : G.Moduli g n (fun _ => 0)) :
      ENNReal.ofReal (F X) =
        originalPlanarWaistSum A hc W0 hs R (fun L => ENNReal.ofReal (f L)) X := by
    unfold F originalPlanarWaistSum actualWaistClassSum
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro σ _
      split_ifs <;> simp only [ENNReal.ofReal_zero]
    · intro σ _
      split_ifs
      · exact hf₀ _
      · exact le_rfl
  have hO (X : G.Moduli g n (fun _ => 0)) :
      ENNReal.ofReal (G₀ X) = planarSum H X R (fun L => ENNReal.ofReal (f L)) :=
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => hf₀ _)
  have hm : Measurable F := by
    convert h.1.ennreal_toReal using 1
    funext X
    rw [← hN X, ENNReal.toReal_ofReal (hF X)]
  have hi : Integrable G₀ (wpProbability G g n) := planarSum_integrable H T MI (by omega) R f hf C hC
  have he : (∫⁻ X, ENNReal.ofReal (F X) ∂wpProbability G g n) =
    ∫⁻ X, ENNReal.ofReal (G₀ X) ∂wpProbability G g n := by
    simp_rw [hN,hO,h.2]
  have hId := (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (Eventually.of_forall hG₀)).mpr hi
  have hIf := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall hF)).mp (fun ht => hId (he.symm.trans ht))
  refine ⟨hIf, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hIf (Eventually.of_forall hF),
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hG₀)] at he
  have hReal := congrArg ENNReal.toReal he
  rwa [ENNReal.toReal_ofReal (integral_nonneg hF), ENNReal.toReal_ofReal (integral_nonneg hG₀)] at hReal

include MI S0 in
/-- Exact signed mean on the physically cut planar-waist source, before
the printed area normalization of W.10. -/
theorem original_planar_waist_signed_mean (hg : 3 ≤ g) (R : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ L ∈ Icc 0 R, |f L| ≤ C) :
    Integrable (originalPlanarWaistSum A hc W0 hs R f) (wpProbability G g n) ∧
      (∫ X, originalPlanarWaistSum A hc W0 hs R f X ∂wpProbability G g n) =
        ∫ X, planarSum H X R f ∂wpProbability G g n := by
  let fp := fun L => max (f L) 0
  let fn := fun L => max (-f L) 0
  have hfp : Measurable fp := hf.max measurable_const
  have hfn : Measurable fn := hf.neg.max measurable_const
  have hp₀ (L : ℝ) : 0 ≤ fp L := le_max_right _ _
  have hn₀ (L : ℝ) : 0 ≤ fn L := le_max_right _ _
  have hp (L : ℝ) (hL : L ∈ Icc 0 R) : |fp L| ≤ C := by
    rw [abs_of_nonneg (hp₀ L)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hC L hL)
  have hn (L : ℝ) (hL : L ∈ Icc 0 R) : |fn L| ≤ C := by
    rw [abs_of_nonneg (hn₀ L)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hC L hL)
  obtain ⟨ip,ep⟩ := original_planar_waist_nonnegative_mean A hc T MI W0 S0 hs hg R fp hfp hp₀ C hp
  obtain ⟨in₀,en⟩ := original_planar_waist_nonnegative_mean A hc T MI W0 S0 hs hg R fn hfn hn₀ C hn
  have he : originalPlanarWaistSum A hc W0 hs R f = fun X =>
      originalPlanarWaistSum A hc W0 hs R fp X - originalPlanarWaistSum A hc W0 hs R fn X := by
    funext X
    unfold originalPlanarWaistSum actualWaistClassSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs
    · exact (positive_negative_identity _).symm
    · rw [sub_zero]
  have ho : (fun X : G.Moduli g n (fun _ => 0) => planarSum H X R f) =
      fun X => planarSum H X R fp - planarSum H X R fn := by
    funext X
    unfold planarSum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => (positive_negative_identity _).symm)
  rw [he]
  refine ⟨ip.sub in₀, ?_⟩
  rw [integral_sub ip in₀,ep,en,ho]
  exact (integral_sub (planarSum_integrable H T MI (by omega) R fp hfp C hp)
    (planarSum_integrable H T MI (by omega) R fn hfn C hn)).symm

include MI S0 in
/-- The finite separating density in W.10 read directly from actual
native cut components and the literal original ambient area. -/
theorem original_planar_waist_physical_density_w10 (hg : 3 ≤ g) (R : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ L ∈ Icc 0 R, |f L| ≤ C) :
    (∫ X, originalPlanarWaistSum A hc W0 hs R f X /
      ((A.model g n X).surface.area univ).toReal ∂wpProbability G g n) =
        ∫ L in Icc 0 R, f L*finiteLeadingWaistDensity P g n L := by
  have hArea (X : G.Moduli g n (fun _ => 0)) :
      ((A.model g n X).surface.area univ).toReal = physicalArea g n := by
    rw [← SB.area_eq_source g n hs X, SB.actualArea g n hs X]
    exact ENNReal.toReal_ofReal (physicalArea_pos g n hs).le
  simp_rw [hArea,integral_div]
  rw [(original_planar_waist_signed_mean A hc T MI W0 S0 hs hg R f hf C hC).2,
    planarSum_signed_mean H T MI (by omega) R f hf C hC, ← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun L => by unfold finiteLeadingWaistDensity; ring

end WP.V5.Local.FiniteDensityLaw
