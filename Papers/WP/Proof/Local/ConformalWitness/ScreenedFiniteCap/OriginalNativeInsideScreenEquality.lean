import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeRootedCapOmission
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeBall
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeArea

/-! The accepted portion of the literal native cap count is exactly the
physical bounded ball readout used in (X.1). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BasedCarrier

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {j : ℕ} {hsRef : WP.Stable 0 (j+3)} (ref : ClassicalWPTypeSource SB 0 (j+3) hsRef)
  (Z : Set (Fin (j+3))) (σ : Set (TotalModuli ref.referencePeripheral Z))

local notation "R" => ref.referencePeripheral
/-- No cap class is gained or lost by replacing the accepted native count
by the finite-window physical screen, with the printed bound 2D+L. -/
theorem native_accepted_cap_root_count_eq_intrinsic_screen
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (d L t D : ℝ) (ht : 0 ≤ t)
    (hBound : FrickeScreenRetainedBound R Z σ (j+2) d L t D) :
    nativeOpenCapRootCount
      (fun p => groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ∧ ¬waistSideDeepCusp p t)
      j d L Γ = (intrinsicRootFrickeWaistCount R Z σ (j+2) d L t (2*D+L) Γ : ℝ≥0∞) := by
  let ok (K : SurfaceGroup) := groupInIntrinsicFrickeScreen R Z σ K
  let A (p : WaistSideRoot) := ok (waistSideGroup p) ∧ ¬waistSideDeepCusp p t
  have hForm (p : WaistSideRoot) : capSideScreen ok (j+2) d L t p ↔ intrinsicFrickeScreenedSide R Z σ (j+2) d L t p := by
    exact ⟨fun ⟨hp,hs,hSep,hL,hC,hA,hF,hT⟩ => ⟨⟨hp,hs,hSep,hL,hC,hA,hT⟩,hF⟩,
      fun ⟨⟨hp,hs,hSep,hL,hC,hA,hT⟩,hF⟩ => ⟨hp,hs,hSep,hL,hC,hA,hF,hT⟩⟩
  have hCapBound : CapScreenRetainedBound ok (j+2) d L t D :=
    fun p hp => intrinsicFrickeScreenedSide_retained_bound R Z σ (j+2) d L t D hBound p ((hForm p).mp hp)
  let N := intrinsicRootFrickeWaistCount R Z σ (j+2) d L t (2*D+L) Γ
  change nativeOpenCapRootCount A j d L Γ = (N : ℝ≥0∞)
  unfold nativeOpenCapRootCount
  apply le_antisymm
  · apply iSup_le
    intro m
    split_ifs with hm
    · obtain ⟨a,ha,hDistinct⟩ := hm
      choose p hp using ha
      have hRoot (i : Fin m) : (p i).val = ((Γ,a i),UpperHalfPlane.I) := (hp i).1
      have hG (i : Fin m) : (p i).val.1.1 = Γ := congrArg (fun (q : (SurfaceGroup × PSL2) × ℍ) => q.1.1) (hRoot i)
      have hX (i : Fin m) : (p i).val.2 = UpperHalfPlane.I := congrArg Prod.snd (hRoot i)
      have hA (i : Fin m) : (p i).val.1.2 = a i := congrArg (fun (q : (SurfaceGroup × PSL2) × ℍ) => q.1.2) (hRoot i)
      have hScreen (i : Fin m) : capSideScreen ok (j+2) d L t (p i) := by
        obtain ⟨hPrim,hS,hSep,hL,hC,hArea,hF,hT⟩ := (hp i).2
        exact ⟨hPrim,hS,hSep,hL,hC,hArea.trans_ne ENNReal.ofReal_ne_top,hF,hT⟩
      have hd : Pairwise fun i i' => ¬cuspConjugate Γ (p i).val.1.2 (p i').val.1.2 := by
        intro i i' hi h
        apply hDistinct hi
        rwa [hA i,hA i'] at h
      obtain ⟨b,hb,hB⟩ := rooted_cap_short_witnesses_of_full_family ok Γ l (j+2) d L t D ht hCapBound
        p hG hX hScreen hd
      exact_mod_cast (le_intrinsicRootFrickeWaistCount_iff R Z σ (j+2) d L t (2*D+L) Γ m).mpr
        ⟨b,fun i => by
          obtain ⟨hD,p,hX,hP⟩ := hb i
          exact ⟨hD,p,hX,(hForm p).mp hP⟩,hB⟩
    · exact zero_le
  · obtain ⟨a,ha,hDist⟩ := (le_intrinsicRootFrickeWaistCount_iff R Z σ (j+2) d L t (2*D+L) Γ N).mp le_rfl
    have hFamily : ∃ a : Fin N → PSL2, (∀ i, nativeOpenCapRootWaist A j d L Γ (a i)) ∧
        Pairwise fun i i' => ¬cuspConjugate Γ (a i) (a i') := by
      refine ⟨a,fun i => ?_,hDist⟩
      obtain ⟨_,p,hp,hS⟩ := ha i
      let lp : SL2Lift (Deck p.val.1.1) := (congrArg (fun (q : (SurfaceGroup × PSL2) × ℍ) => q.1.1) hp).symm ▸ l
      have hArea := actual_intrinsic_fricke_screen_side_area j ref Z σ p lp d L t hS
      obtain ⟨hPrim,hSimple,hSep,hLen,hC,_,hF,hT⟩ := (hForm p).mpr hS
      exact ⟨p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,hF,hT⟩
    apply le_iSup_of_le N
    rw [ite_eq_left hFamily]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
