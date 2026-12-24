import Papers.WP.Proof.Spectral.Huang.AllGenusShortCurveMean.Count
import Papers.WP.Proof.Spectral.Huang.InverseShortCurveMean.Classes

/-! The same coherent SL lift and original unoriented closed short-class
catalogue, each class once. No genus restriction or orientation factor. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped BigOperators ENNReal MatrixGroups UpperHalfPlane
universe u v w z
namespace WP.V5.Spectral.AllGenusShort
open WP WP.External WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.Spectral.InverseShort WP.V5.Spectral.ShortCount
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCollar WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A Top)

include Top A AC in
theorem short_class_card_eq_simple_count {g n : ℕ} (X : G.Moduli g n (fun _=>0))
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hf : OrbitSurface.area l.group univ≠⊤) (d : ℝ) (hd : d ≤ 1/4) :
    ((ActualSurface.shortClassesOfFiniteArea l.group hf d).card : ℝ)=
      simpleCurveCount H X d := by
  classical
  let e := ambientPrimitiveClassEquiv A Top AC X l
  let s := ActualSurface.shortClassesOfFiniteArea l.group hf d
  have hmap : s.map e.symm.toEmbedding = simpleLengthFamily (H := H) X d := by
    apply Finset.ext
    intro gamma
    constructor
    · intro hg
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hg
      have hl : Classes.length l.group c  ≤  d :=
        (ActualSurface.mem_shortClassesOfFiniteArea l.group hf d c).mp hc
      have heq := ambientPrimitiveClassEquiv_length A Top AC X l (e.symm c)
      change Classes.length l.group (e (e.symm c)) = H.length (e.symm c) at heq
      rw [e.apply_symm_apply c] at heq
      apply (mem_simpleLengthFamily (H := H) X d _).mpr
      refine ⟨by rwa [heq] at hl, ?_⟩
      apply actual_short_core_preimage_simple A Top AC X l hf c
      apply (mem_shortCoreClasses l.group hf c).mpr
      have hhalf : d < 2 * epsilon := by norm_num [epsilon] at ⊢; linarith
      exact hl.trans_lt hhalf
    · intro hg
      have hl := ((mem_simpleLengthFamily (H := H) X d gamma).mp hg).1
      apply Finset.mem_map.mpr
      refine ⟨e gamma, ?_, e.symm_apply_apply gamma⟩
      apply (ActualSurface.mem_shortClassesOfFiniteArea l.group hf d (e gamma)).mpr
      change Classes.length l.group (e gamma)  ≤  d
      rw [show Classes.length l.group (e gamma) = H.length gamma from
        ambientPrimitiveClassEquiv_length A Top AC X l gamma]
      exact hl
  unfold simpleCurveCount
  rw [←hmap,Finset.card_map]

variable (MI : MirzakhaniIntegration G H Top)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)

include Top MI A AC B W Slices M N in
/-- Actual sourceLift inverse classes with CLOSED d<=1/4, all genera. -/
theorem actual_source_short_class_mean_all_genera (a : ℝ) (ha : 0<a) :
    ∃C : ℝ,0<C ∧ ∃N0 : ℕ,3 ≤ N0 ∧
      ∀g n : ℕ,N0 ≤ n → a*(g:ℝ) ≤ (n:ℝ) → ∀hs : Stable g n,
      ∀d : ℝ,0 ≤ d → d ≤ 1/4 → 
        Integrable (fun X : G.Moduli g n (fun _=>0) =>
          shortInverseClassSum (sourceLift W g n hs X).group
            (source_actual_area_finite W hs X) d) (wpProbability G g n) ∧
        (∫X : G.Moduli g n (fun _=>0),
          shortInverseClassSum (sourceLift W g n hs X).group
            (source_actual_area_finite W hs X) d ∂wpProbability G g n) ≤ C*(n:ℝ)*d := by
  obtain ⟨C,hC,N0,hN0,hmain⟩ :=
    actual_inverse_short_curve_mean_all_genera Top MI A AC B W Slices M N a ha
  refine ⟨C,hC,N0,hN0,?_⟩
  intro g n hn hden hs d hd hd4
  have he : (fun X : G.Moduli g n (fun _=>0) =>
      shortInverseClassSum (sourceLift W g n hs X).group (source_actual_area_finite W hs X) d)=
      fun X=>simpleInverseSum (H:=H) X d := by
    funext X
    exact actual_short_class_sum_eq_simple Top A AC X (sourceLift W g n hs X)
      (source_actual_area_finite W hs X) d hd4
  rw [he]
  exact hmain g n hn hden d hd (by linarith)

include Top MI A AC B W Slices M N in
/-- The original finite unoriented Γ-class count has the same quadratic
mean, with no extra multiplicity and the same closed physical cutoff. -/
theorem actual_source_short_class_count_mean_all_genera (a : ℝ) (ha : 0<a) :
    ∃C : ℝ,0<C ∧ ∃N0 : ℕ,3 ≤ N0 ∧
      ∀g n : ℕ,N0 ≤ n → a*(g:ℝ) ≤ (n:ℝ) → ∀hs : Stable g n,
      ∀d : ℝ,0 ≤ d → d ≤ 1/4 → 
        Integrable (fun X : G.Moduli g n (fun _=>0) =>
          ((ActualSurface.shortClassesOfFiniteArea (sourceLift W g n hs X).group
            (source_actual_area_finite W hs X) d).card : ℝ)) (wpProbability G g n) ∧
        (∫X : G.Moduli g n (fun _=>0),
          ((ActualSurface.shortClassesOfFiniteArea (sourceLift W g n hs X).group
            (source_actual_area_finite W hs X) d).card : ℝ) ∂wpProbability G g n) ≤ C*(n:ℝ)*d^2 := by
  obtain ⟨C,hC,N0,hN0,hmain⟩ :=
    actual_short_simple_count_mean_all_genera H Top MI A AC B W Slices M N a ha
  refine ⟨C,hC,N0,hN0,?_⟩
  intro g n hn hden hs d hd hd4
  have he : (fun X : G.Moduli g n (fun _=>0) =>
      ((ActualSurface.shortClassesOfFiniteArea (sourceLift W g n hs X).group
        (source_actual_area_finite W hs X) d).card : ℝ))=
      fun X=>simpleCurveCount H X d := by
    funext X
    exact short_class_card_eq_simple_count Top A AC X (sourceLift W g n hs X)
      (source_actual_area_finite W hs X) d hd4
  rw [he]
  exact hmain g n hn hden d hd (by linarith)

end WP.V5.Spectral.AllGenusShort
