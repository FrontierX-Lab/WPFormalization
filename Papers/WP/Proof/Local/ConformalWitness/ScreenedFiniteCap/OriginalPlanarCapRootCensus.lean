import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapFibreArea

/-! The native rooted witness count is the finite census of its actual
original planar waists at the same physical point. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.WordGraphBorel WP.V5.Local.BasedCarrier
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.LiteralCutTransplant
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "B₀" => A.model g n X
local notation "Γ₀" => SB.group g n hs X
local notation "l₀" => CoherentLift.chosenWPLift W g n hs X
open scoped Classical in
local instance : DiscreteTopology (l₀).group := CoherentLift.source_lift_discrete (B₀).surface l₀
open scoped Classical in
local instance : IsCancelSMul (l₀).group ℍ := CoherentLift.source_lift_free (B₀).surface l₀

open scoped Classical in
/-- The original planar waists selected at this actual root. The lower
endpoint, shape test and cusp depth are retained before counting. -/
abbrev OriginalAcceptedPlanarCapWindow (accepts : WaistSideRoot → Prop)
    (j : ℕ) (d L : ℝ) (z : ℍ) :=
  {s : OriginalPlanarCapWindow A hc W hs X j L //
    d ≤ (B₀).curves.length (s.val.val 0) ∧
      projection Γ₀ z ∈ originalPlanarCapFibre A hc W hs X j L s ∧
      ∃ (a : NativeAxialPrimitive Γ₀) (hz : z ∉ translatedAxis Γ₀ a.val),
        nativeTuple B₀ (hc g n X) l₀ s.val 0 = nativeAxialClass Γ₀ l₀ a ∧
        accepts ⟨((Γ₀,a.val),z),a.property.1.1,a.property.2,hz⟩}

open scoped Classical in
private theorem length_of_native_planar_cap_waist (j : ℕ) (L : ℝ)
    (s : OriginalPlanarCapWindow A hc W hs X j L)
    (a : NativeAxialPrimitive Γ₀)
    (ha : nativeTuple B₀ (hc g n X) l₀ s.val 0 = nativeAxialClass Γ₀ l₀ a) :
    pslWaistLength a.val = (B₀).curves.length (s.val.val 0) := by
  rw [← nativeAxialClass_length Γ₀ l₀ a, ← ha]
  exact CoherentLift.primitiveEquiv_length (B₀).surface (hc g n X) (B₀).curves l₀ (s.val.val 0)

open scoped Classical in
private theorem original_planar_cap_window_primitive_injective (j : ℕ) (L : ℝ) :
    Function.Injective (fun s : OriginalPlanarCapWindow A hc W hs X j L =>
      nativeTuple B₀ (hc g n X) l₀ s.val 0) := by
  intro s s' h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  rw [Fin.eq_zero i]
  exact (CoherentLift.primitiveEquiv (B₀).surface (hc g n X) (B₀).curves l₀).injective h

set_option maxHeartbeats 0 in
-- The two finite counts require transporting representatives along the original quotient.
open scoped Classical in
/-- Exact census at any actual root of the original finite WP source.
The supremum counts unoriented conjugacy classes once, and the finite
side uses the literal original planar waist catalogue. -/
theorem actual_native_cap_root_census (accepts : WaistSideRoot → Prop) (j : ℕ) (d L : ℝ) (z : ℍ)
    (hA : 2 * ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) < area Γ₀ univ) :
    (⨆ m : ℕ, if ∃ a : Fin m → PSL2, (∀ i, nativeOpenCapRootWaistAt accepts j d L z Γ₀ (a i)) ∧
      Pairwise (fun i i' => ¬cuspConjugate Γ₀ (a i) (a i')) then (m : ℝ≥0∞) else 0) =
      (Fintype.card (OriginalAcceptedPlanarCapWindow A hc W hs X accepts j d L z) : ℝ≥0∞) := by
  let V := OriginalAcceptedPlanarCapWindow A hc W hs X accepts j d L z
  have hInto (m : ℕ) (a : Fin m → PSL2)
      (hA₀ : ∀ i, nativeOpenCapRootWaistAt accepts j d L z Γ₀ (a i))
      (hd : Pairwise (fun i i' => ¬cuspConjugate Γ₀ (a i) (a i'))) :
      m ≤ Fintype.card V := by
    have hNative (i : Fin m) : IsPrimitiveIn (Γ₀).val.group (a i) ∧ IsAxial (a i) := by
      obtain ⟨p,hp,hPrim,_,_,_,_,_,_⟩ := hA₀ i
      have hAx := p.property.2.1
      rw [hp] at hPrim hAx
      exact ⟨hPrim,hAx⟩
    let b (i : Fin m) : NativeAxialPrimitive Γ₀ := ⟨a i,(hNative i).1,(hNative i).2⟩
    have hInc (i : Fin m) : ∃ s : V,
        nativeTuple B₀ (hc g n X) l₀ s.val.val 0 = nativeAxialClass Γ₀ l₀ (b i) := by
      obtain ⟨hLower,s,hWaist,hIn,hRoot,hAccept⟩ :=
        (original_cap_root_test_iff_planar_window A hc W hs X accepts j d L hA (b i) z).mp (hA₀ i)
      refine ⟨⟨s,?_,hIn, b i,hRoot,hWaist,hAccept⟩,hWaist⟩
      rwa [← length_of_native_planar_cap_waist A hc W hs X j L s (b i) hWaist]
    choose s hs using hInc
    have hInj : Function.Injective s := by
      intro i i' heq
      by_contra hne
      apply hd hne
      apply (nativeAxialClass_eq_iff Γ₀ l₀ (b i) (b i')).mp
      exact (hs i).symm.trans (heq ▸ hs i')
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective s hInj
  apply le_antisymm
  · apply iSup_le
    intro m
    split_ifs with hm
    · obtain ⟨a,ha,hd⟩ := hm
      exact_mod_cast hInto m a ha hd
    · exact zero_le
  · let m := Fintype.card V
    let e : Fin m ≃ V := (Fintype.equivFin V).symm
    have hWitness (i : Fin m) : ∃ a : NativeAxialPrimitive Γ₀,
        nativeTuple B₀ (hc g n X) l₀ (e i).val.val 0 = nativeAxialClass Γ₀ l₀ a ∧
        nativeOpenCapRootWaistAt accepts j d L z Γ₀ a.val := by
      obtain ⟨hLower,hIn,a,hz,hWaist,hAccept⟩ := (e i).property
      refine ⟨a,hWaist,
        (original_cap_root_test_iff_planar_window A hc W hs X accepts j d L hA a z).mpr ?_⟩
      refine ⟨?_,(e i).val,hWaist,hIn,hz,hAccept⟩
      rwa [length_of_native_planar_cap_waist A hc W hs X j L (e i).val a hWaist]
    choose a hClass hA₀ using hWitness
    have hDist : Pairwise (fun i i' => ¬cuspConjugate Γ₀ (a i).val (a i').val) := by
      intro i i' hne hConj
      apply hne
      apply e.injective
      apply Subtype.ext
      apply original_planar_cap_window_primitive_injective A hc W hs X j L
      exact (hClass i).trans (((nativeAxialClass_eq_iff Γ₀ l₀ (a i) (a i')).mpr hConj).trans
        (hClass i').symm)
    apply le_iSup_of_le m
    rw [ite_eq_left ⟨fun i => (a i).val,hA₀,hDist⟩]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
