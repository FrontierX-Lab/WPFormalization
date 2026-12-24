import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.BadCapRootedWaist
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeRootCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeArea

/-! Qualified roots in the exact Fricke screen count actual original
closed bad caps. Distinct primitive waists cannot contribute to one cap. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Local.WordGraphBorel
open WP.V5.Local.BasedCarrier WP.V5.Local.AxisIntersection
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Stage1.LiteralCutTransplant

private theorem local_finite_cap_area_nonneg (j : ℕ) : 0 ≤ localFiniteCapArea j := by
  unfold localFiniteCapArea
  positivity

/-- The exact intrinsic fixed-type screen counts distinct closed bad caps
of that same physical area on its original sampled surface. -/
theorem actual_intrinsic_fixed_screen_count_le_bad_caps
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc}
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (h : ℝ) (j : ℕ) {hRef : WP.Stable 0 (j+3)} (ref : ClassicalWPTypeSource SB 0 (j+3) hRef)
    (Z : Set (Fin (j+3))) (σ : Set (TotalModuli ref.referencePeripheral Z))
    (d t B : ℝ) :
    (intrinsicRootFrickeWaistCount ref.referencePeripheral Z σ (j+2) d
        (h * localFiniteCapArea j) t B Γ : ℝ≥0∞) ≤
      (({K ∈ nativePSLBadGeodesicCaps Γ l h | root Γ ∈ interior K ∧
        area Γ K = ENNReal.ofReal (localFiniteCapArea j)}.encard : ℕ∞) : ℝ≥0∞) := by
  classical
  let L := h * localFiniteCapArea j
  let m := intrinsicRootFrickeWaistCount ref.referencePeripheral Z σ (j+2) d L t B Γ
  let Q : Set (Set (OrbitSurface Γ)) := {K ∈ nativePSLBadGeodesicCaps Γ l h |
    root Γ ∈ interior K ∧ area Γ K = ENNReal.ofReal (localFiniteCapArea j)}
  obtain ⟨b,hb,hDistinct⟩ :=
    (le_intrinsicRootFrickeWaistCount_iff ref.referencePeripheral Z σ (j+2) d L t B Γ m).mp le_rfl
  have hOff (i : Fin m) :
      b i ∈ Γ.val.group ∧ IsAxial (b i) ∧ UpperHalfPlane.I ∉ translatedAxis Γ (b i) := by
    obtain ⟨_,q,hq,_⟩ := hb i
    have hSide := q.property
    change q.val.1.2 ∈ q.val.1.1.val.group ∧ IsAxial q.val.1.2 ∧
      q.val.2 ∉ translatedAxis q.val.1.1 q.val.1.2 at hSide
    rwa [hq] at hSide
  let p (i : Fin m) : WaistSideRoot := ⟨((Γ,b i),UpperHalfPlane.I),hOff i⟩
  have hScreen (i : Fin m) : intrinsicFrickeScreenedSide ref.referencePeripheral Z σ (j+2) d L t (p i) := by
    obtain ⟨_,q,hq,hS⟩ := hb i
    exact (Subtype.ext hq : q = p i) ▸ hS
  let a (i : Fin m) : NativeAxialPrimitive Γ := ⟨b i,(hScreen i).1.1,(hOff i).2.1⟩
  let K (i : Fin m) : Set (OrbitSurface Γ) := closure (waistOpenSide Γ (a i).val UpperHalfPlane.I)
  have hCap (i : Fin m) : K i ∈ Q ∧ frontier (K i) = projection Γ '' axisSet (a i).val := by
    have hArea := actual_intrinsic_fricke_screen_side_area j ref Z σ (p i) l d L t (hScreen i)
    have hWidth : pslWaistLength (a i).val ≤ h * (waistOpenSideArea Γ (a i).val UpperHalfPlane.I).toReal := by
      change waistOpenSideArea Γ (a i).val UpperHalfPlane.I = _ at hArea
      rw [hArea, ENNReal.toReal_ofReal (local_finite_cap_area_nonneg j)]
      exact (hScreen i).1.2.2.2.1.2
    obtain ⟨hC,hRoot,hAreaK,hFront⟩ := actual_waist_side_yields_rooted_bad_cap Γ l
      (a i) (hScreen i).1.2.1 UpperHalfPlane.I (hOff i).2.2 (hScreen i).1.2.2.1 h
      (hScreen i).1.2.2.2.2.2.1 hWidth
    exact ⟨⟨hC,hRoot,hAreaK.trans hArea⟩,hFront⟩
  have hKI := rooted_bad_cap_assignment_injective Γ l a K hDistinct (fun i => (hCap i).2)
  have hI : Set.range K ⊆ Q := by rintro _ ⟨i,rfl⟩; exact (hCap i).1
  have hCard : (Set.range K).encard = (m : ℕ∞) := by
    let e : ↑(Set.univ : Set (Fin m)) ≃ ↑(Set.range K) :=
      (Equiv.Set.univ (Fin m)).trans (Equiv.ofInjective K hKI)
    rw [← Set.encard_congr e, Set.encard_univ]
    simp
  change (m : ℝ≥0∞) ≤ (Q.encard : ℝ≥0∞)
  rw [← ENat.toENNReal_coe]
  exact ENat.toENNReal_mono (hCard ▸ Set.encard_le_encard hI)

end WP.V5.Local.ConformalWitness.AnchoredHull
