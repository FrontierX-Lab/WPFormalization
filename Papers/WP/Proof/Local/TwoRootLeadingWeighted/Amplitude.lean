import Papers.WP.Proof.Local.TwoRootLeadingWeighted.Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators ENNReal
namespace WP.V5.Stage1.TwoRootWeighted
open Set MeasureTheory WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.Spectral
open WP.Task2.CoefficientsWindows
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

/-- Exact root-side reorder, using a real cusp allocation at this root only.
No stability of any exterior component is assumed. -/
theorem actual_root_physical_volume {r q k : ℕ} (S : CutSkeleton r q)
    (w : Fin q) (lab : Fin k ≃ {e : Fin r × Fin 2 // S.edgeVertex e=w})
    (a : ℕ) (st : WP.Stable 0 (a+k)) (y : PositiveLengths r) :
    wpVolume G 0 (S.degree w+a)
      (extendBoundaryLengths (S.degree w+a) (physicalLengths S y.val w)) =
    wpVolume G 0 (a+k) (carrierBoundaryLengths a (fun i=>y.val (lab i).val.1)) := by
  let sigma : Fin a → Fin q := fun _=>w
  let D := S.cutData (fun _=>0) sigma
  have hh : cutCuspHistogram sigma w=a := by
    simp [cutCuspHistogram_eq_card,sigma]
  have hd : S.degree w=k := by
    change Fintype.card {e : Fin r × Fin 2 // S.edgeVertex e=w}=k
    simpa only [Fintype.card_fin] using (Fintype.card_congr lab).symm
  have hs : WP.Stable (D.genus w) (D.boundaryCount w) := by
    apply (stable_iff S (fun _=>0) sigma w).mpr
    simpa only [hh,hd,Nat.add_comm] using st
  have h1 := actual_component_volume S P G (fun _=>0) sigma y.val
    (fun i=>(y.property i).le) w hs
  have h2 := WP.V5.Stage1.PairKernelFold.actual_component_volume_cusp_first
    D w lab hs y.val (fun i=>(y.property i).le) (G:=G)
  rw [hh] at h1
  rw [cuspCount_histogram S (fun _=>0) sigma w,hh] at h2
  exact h1.symm.trans h2

variable {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
local notation "S2" => twoRootSkeleton p (Equiv.refl _)

theorem first_physical_root_volume (a : ℕ) (st : WP.Stable 0 (a+k1))
    (y : PositiveLengths (Fintype.card p.Edge)) :
    wpVolume G 0 ((S2).degree (selectedRoots p 0)+a)
      (extendBoundaryLengths ((S2).degree (selectedRoots p 0)+a)
        (physicalLengths (S2) y.val (selectedRoots p 0))) =
      wpVolume G 0 (a+k1) (carrierBoundaryLengths a (firstSourceLengths p y).val) := by
  let sigma : Fin a → Fin (Fintype.card (Vertex p)+1) := fun _=>selectedRoots p 0
  have h := actual_root_physical_volume (S2) (selectedRoots p 0)
    (WP.V5.Stage1.PositivePairSource.independentFirstLab p (Equiv.refl _) (fun _=>0) sigma) a st y (G:=G)
  have hv := WP.V5.Stage1.PairKernelFold.independent_first_source_vector
    p (Equiv.refl _) (fun _=>0) sigma y
  have he : positiveLengthEquiv (Equiv.refl _).symm y=y := by
    apply Subtype.ext
    rfl
  rw [he] at hv
  exact h.trans (congrArg (fun L=>wpVolume G 0 (a+k1) (carrierBoundaryLengths a L)) hv.symm)

theorem second_physical_root_volume (a : ℕ) (st : WP.Stable 0 (a+k2))
    (y : PositiveLengths (Fintype.card p.Edge)) :
    wpVolume G 0 ((S2).degree (selectedRoots p 1)+a)
      (extendBoundaryLengths ((S2).degree (selectedRoots p 1)+a)
        (physicalLengths (S2) y.val (selectedRoots p 1))) =
      wpVolume G 0 (a+k2) (carrierBoundaryLengths a (secondSourceLengths p y).val) := by
  let sigma : Fin a → Fin (Fintype.card (Vertex p)+1) := fun _=>selectedRoots p 1
  have h := actual_root_physical_volume (S2) (selectedRoots p 1)
    (WP.V5.Stage1.PositivePairSource.independentSecondLab p (Equiv.refl _) (fun _=>0) sigma) a st y (G:=G)
  have hv := WP.V5.Stage1.PairKernelFold.independent_second_source_vector
    p (Equiv.refl _) (fun _=>0) sigma y
  have he : positiveLengthEquiv (Equiv.refl _).symm y=y := by
    apply Subtype.ext
    rfl
  rw [he] at hv
  exact h.trans (congrArg (fun L=>wpVolume G 0 (a+k2) (carrierBoundaryLengths a L)) hv.symm)

/-- Scalar cancellation is valid even at zero volumes, with the genuine
zero-measure compatibility supplied separately by actual integral producers. -/
theorem two_root_scalar_cancellation (I0 I1 V0 V1 P0 P1 : ℝ)
    (h0 : V0=0→I0=0) (h1 : V1=0→I1=0) :
    (I0/V0)*(I1/V1)*((V0/P0)*(V1/P1))=(I0/P0)*(I1/P1) := by
  by_cases hv0 : V0=0
  · simp [hv0,h0 hv0]
  by_cases hv1 : V1=0
  · simp [hv1,h1 hv1]
  calc
    _ = ((I0/V0)*V0/P0)*((I1/V1)*V1/P1) := by ring
    _ = _ := by rw [div_mul_cancel₀ I0 hv0,div_mul_cancel₀ I1 hv1]

theorem first_root_degree : (S2).degree (selectedRoots p 0)=k1 := by
  change Fintype.card (CarrierSide ((S2).cutData (fun _=>0) (fun i : Fin 0=>Fin.elim0 i))
    (selectedRoots p 0))=k1
  simpa only [Fintype.card_fin] using
    (Fintype.card_congr (WP.V5.Stage1.PositivePairSource.independentFirstLab
      (k1:=k1) (k2:=k2) p (Equiv.refl _) (fun _=>0) (fun i : Fin 0=>Fin.elim0 i))).symm

theorem second_root_degree : (S2).degree (selectedRoots p 1)=k2 := by
  change Fintype.card (CarrierSide ((S2).cutData (fun _=>0) (fun i : Fin 0=>Fin.elim0 i))
    (selectedRoots p 1))=k2
  simpa only [Fintype.card_fin] using
    (Fintype.card_congr (WP.V5.Stage1.PositivePairSource.independentSecondLab
      (k1:=k1) (k2:=k2) p (Equiv.refl _) (fun _=>0) (fun i : Fin 0=>Fin.elim0 i))).symm

/-- The selected-root product uses precisely the two SAME-G actual cusp-first volumes. -/
theorem actual_two_root_volume_product (d : Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a0 a1 : ℕ) (hd0 : d (selectedRoots p 0)=a0) (hd1 : d (selectedRoots p 1)=a1)
    (st0 : WP.Stable 0 (a0+k1)) (st1 : WP.Stable 0 (a1+k2))
    (y : PositiveLengths (Fintype.card p.Edge)) :
    rootVolumeProduct P G (S2) (roots p) (fun _=>0) d y.val =
    (wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths p y).val)/
      (2*Real.pi^2)^WP.dimension 0 (a0+k1))*
    (wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths p y).val)/
      (2*Real.pi^2)^WP.dimension 0 (a1+k2)) := by
  subst a0
  subst a1
  have h01 : selectedRoots p 0≠selectedRoots p 1 := by
    intro h
    exact (by decide : (0 : Fin 2)≠1) ((selectedRoots_injective p) h)
  simp only [rootVolumeProduct,roots,Finset.prod_pair h01]
  rw [first_physical_root_volume p _ st0 y,second_physical_root_volume p _ st1 y]
  rw [first_root_degree,second_root_degree,Nat.add_comm k1,Nat.add_comm k2]

/-- Actual loop-free rank, derived from a genuine candidate, not assumed as a bound. -/
theorem candidate_edge_count (v : Fin (Fintype.card (Vertex p)+1))
    (hv : v∈WP.V5.Stage1.LeadingCandidates.leadingCandidates (S2) (roots p) (fun _=>0)) :
    Fintype.card p.Edge=k1+k2 := by
  have hp := candidate_pairs_empty p v hv
  change Fintype.card (↥p.pairs ⊕ ↥p.externalSlots)=k1+k2
  simp [Fintype.card_sum,SlotPattern.externalSlots,hp]

end WP.V5.Stage1.TwoRootWeighted
