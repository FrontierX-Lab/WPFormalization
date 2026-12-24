import Papers.WP.Proof.Geometry.ActualCompleteFiniteType
import Papers.WP.Proof.Geometry.ActualModifiedArea.SourceStatistic
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.FilledCapDiskGluing

/-! Identify the particular old WP filling using its geometric genus
and its actual attaching disks at the same compact-core depth. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Set MeasureTheory Topology
open scoped Classical UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.ModifiedArea
open WP.Topology.StandardOrientable

/-- Filling every boundary circle of a compact standard surface
with an embedded disk gives the closed surface of the same genus. The given disks and the core
are subspaces of the same Hausdorff carrier. -/
def ClosedStandardBoundaryCapping (g : ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (K : Set X) (B : Set K) (ι : Type) [Finite ι],
    IsCompact K → Nonempty (PairModel K B g (Nat.card ι)) →
    ∀ (lab : ConnectedComponents B ≃ ι) (D : ι → ClosedParameterDisk 1 → X),
      (∀ i, IsClosedEmbedding (D i)) →
      Pairwise (fun i j => Disjoint (range (D i)) (range (D j))) →
      (∀ i, K ∩ range (D i) = D i '' {v | ‖v.val‖ = 1}) →
      (∀ i, K ∩ range (D i) = (fun p : B => p.val.val) ''
        {p | lab (ConnectedComponents.mk p) = i}) →
      Nonempty ((K ∪ ⋃ i, range (D i) : Set X) ≃ₜ WP.Topology.StandardOrientable.model g 0)

/-- The planar specialization used by the original sphere construction. -/
def ClosedPlanarBoundaryCapping : Prop := ClosedStandardBoundaryCapping 0

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual compact core and the actual closed cusp disks supply all
the premises of ordinary boundary capping at one common depth. -/
theorem actual_filled_genus_of_core_genus (g : ℕ) (hCap : ClosedStandardBoundaryCapping g)
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (hg : geometricGenus Γ hf = g) :
    Nonempty (FilledPoint Γ ≃ₜ WP.Topology.StandardOrientable.model g 0) := by
  let T := corePairData Γ hf
  let d := T.depth
  let K := deepParabolicTruncation Γ d
  let Z := oldPoint Γ '' K
  let B := coreBoundary Γ d
  have hd : 0 < d := T.positive
  have hSmall : d < fillCut := T.small
  have hQuarter : d < 1/4 := hSmall.trans_le fillCut_small
  let C := ParabolicCuspClass Γ
  let : Finite C := finite_parabolicCuspClass Γ hf
  let e : K ≃ₜ Z := (oldPoint_isOpenEmbedding Γ).isEmbedding.homeomorphImage K
  let BZ : Set Z := e.symm ⁻¹' B
  let eB : B ≃ₜ BZ := e.subtype (fun x => by simp [BZ])
  let eF := coreBoundaryHomeomorph Γ d
  let lab := (componentsEquiv eB.symm).trans ((componentsEquiv eF).trans
    (actualCoreBoundaryComponentsEquiv Γ hf d hd hQuarter))
  let D (c : C) := unitClosedCenterDisk Γ c (cuspDiskRadius d) (cuspDiskRadius_pos d)
    (cuspDiskRadius_strictMono hd hSmall)
  have hK : IsCompact K := isCompact_deepParabolicTruncation Γ hf d hd
  have hZ : IsCompact Z := hK.image (continuous_oldPoint Γ)
  have hPair : Nonempty (PairModel K B g (Nat.card C)) := by
    change geometricGenus Γ hf = g at hg
    have h : T.genus = g := hg
    simpa only [h,cuspNumber] using (show Nonempty (PairModel K B T.genus (cuspNumber Γ)) from ⟨T.pair⟩)
  obtain ⟨E⟩ := hPair
  have hZPair : Nonempty (PairModel Z BZ g (Nat.card C)) :=
    ⟨⟨e.symm.trans E.homeomorph,fun x => E.mem_boundary_iff (e.symm x)⟩⟩
  obtain ⟨hCover,hDis,hSeam⟩ := actual_filled_cap_glues_closed_depth_disks
    Γ univ d hd hSmall (fun _ => subset_univ _)
  have hAll : (Z ∪ ⋃ i : C, range (D i) : Set (FilledPoint Γ)) = univ := by
    rw [← show oldPoint Γ '' univ ∪ AddedCenters Γ = univ by
      apply eq_univ_of_forall
      intro x
      cases x with
      | inl q => exact Or.inl ⟨q,mem_univ _,rfl⟩
      | inr c => exact Or.inr ⟨c,rfl⟩]
    simpa only [Z,K,D,univ_inter] using hCover.symm
  have hSeam' (c : C) : Z ∩ range (D c) = oldPoint Γ '' frontier (cuspClassRegionAt Γ d c) :=
    by simpa only [Z,K,D,univ_inter] using hSeam c
  have hLabel (p : BZ) (c : C) : lab (ConnectedComponents.mk p) = c ↔
      (e.symm p.val).val ∈ frontier (cuspClassRegionAt Γ d c) := by
    let x := eF (eB.symm p)
    have hEq (c' : C) (hx : x.val ∈ frontier (cuspClassRegionAt Γ d c')) :
        lab (ConnectedComponents.mk p) = c' := by
      change actualCoreBoundaryComponentsEquiv Γ hf d hd hQuarter
        (eF.continuous.connectedComponentsMap (eB.symm.continuous.connectedComponentsMap
          (ConnectedComponents.mk p))) = c'
      simpa [x] using actualCoreBoundaryComponentsEquiv_mk Γ hf d hd hQuarter c' x hx
    have hp : x.val = (e.symm p.val).val := rfl
    rw [←hp]
    refine ⟨?_,hEq c⟩
    intro hc
    obtain ⟨c',h'⟩ := mem_iUnion.mp ((actualCoreFrontier_eq_cuspClass_frontiers
      Γ hf d hd hQuarter).subset x.property)
    have h : c = c' := hc.symm.trans (hEq c' h')
    exact h.symm ▸ h'
  have hLabelSeam (c : C) : Z ∩ range (D c) = (fun p : BZ => p.val.val) ''
      {p | lab (ConnectedComponents.mk p) = c} := by
    rw [hSeam' c]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hF : x ∈ frontier K := (actualCoreFrontier_eq_cuspClass_frontiers
        Γ hf d hd hQuarter).symm ▸ mem_iUnion.mpr ⟨c,hx⟩
      let z : K := ⟨x,(WP.Geometry.HyperbolicCompactCore.isOpen_parabolicThinPart
        Γ d).isClosed_compl.frontier_subset hF⟩
      refine ⟨eB ⟨z,hF⟩,?_,rfl⟩
      apply (hLabel _ _).mpr
      change (e.symm (e z)).val ∈ _
      rwa [e.symm_apply_apply]
    · rintro ⟨p,hp,rfl⟩
      refine ⟨(e.symm p.val).val,(hLabel p c).mp hp,?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply p.val)
  obtain ⟨homeo⟩ := hCap (FilledPoint Γ) Z BZ C hZ hZPair lab D
    (fun c => unitClosedCenterDisk_isClosedEmbedding Γ c _ _ _) hDis
    (fun c => (hSeam' c).trans (image_unitClosedCenterDisk_boundary Γ d hd hSmall c).symm) hLabelSeam
  exact ⟨(Homeomorph.Set.univ _).symm.trans ((Homeomorph.setCongr hAll.symm).trans homeo)⟩

theorem actual_filled_sphere_of_core_genus_zero (hCap : ClosedPlanarBoundaryCapping)
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (hg : geometricGenus Γ hf = 0) :
    Nonempty (FilledPoint Γ ≃ₜ WP.Topology.StandardOrientable.model 0 0) :=
  actual_filled_genus_of_core_genus Γ 0 hCap hf hg

universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- The actual geometric genus comes from the genuine horocyclic core.
Its area and its complete physical cusp dictionary identify that genus
with the given WP genus on the same source. -/
theorem wp_lift_geometric_genus (W : ClassicalWPSource SB) (g n : ℕ)
    (hs : WP.Stable g n) (Y : G.Moduli g n (fun _ => 0)) :
    let C := (W.typeData g n hs).sourceCusps Y
    letI := C.discrete
    letI := C.free
    ∀ hf : OrbitSurface.area C.lift.group univ ≠ ⊤, geometricGenus C.lift.group hf = g := by
  let C := (W.typeData g n hs).sourceCusps Y
  let := C.discrete
  let := C.free
  dsimp only
  intro hf
  let Δ := C.lift.group
  have hCount : cuspNumber Δ = n := by
    rw [cuspNumber,←Nat.card_congr (C.labels.trans (sourceCuspEquiv C)),Nat.card_fin]
  have hArea := (geometric_gauss_bonnet Δ hf).symm.trans (source_lift_total_area W hs Y)
  have hsR : (2:ℝ) ≤ 2*(g:ℝ)+(n:ℝ) := by exact_mod_cast (Nat.le_of_lt hs)
  have he := congrArg ENNReal.toReal hArea
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))] at he
  have hReal : (negativeEuler Δ hf : ℝ) = 2*(g:ℝ)-2+(n:ℝ) :=
    mul_left_cancel₀ (by positivity : (2*Real.pi:ℝ) ≠ 0) he
  have hNat : negativeEuler Δ hf + 2 = 2*g+n := by
    exact_mod_cast (show (negativeEuler Δ hf : ℝ)+2 = 2*(g:ℝ)+(n:ℝ) by linarith)
  have hGeom := negativeEuler_eq Δ hf
  rw [hCount] at hGeom
  change geometricGenus Δ hf = g
  omega

/-- The original filled genus-zero WP source is the sphere, using
ordinary capping only after identifying its actual compact core and
attaching disks. -/
theorem wp_filled_sphere (hCap : ClosedPlanarBoundaryCapping) (W : ClassicalWPSource SB)
    (n : ℕ) (hs : WP.Stable 0 n) (Y : G.Moduli 0 n (fun _ => 0)) :
    let C := (W.typeData 0 n hs).sourceCusps Y
    letI := C.discrete
    letI := C.free
    Nonempty (FilledPoint C.lift.group ≃ₜ WP.Topology.StandardOrientable.model 0 0) := by
  let C := (W.typeData 0 n hs).sourceCusps Y
  let := C.discrete
  let := C.free
  have hf : OrbitSurface.area C.lift.group univ ≠ ⊤ :=
    (source_lift_total_area W hs Y).trans_ne ENNReal.ofReal_ne_top
  exact actual_filled_sphere_of_core_genus_zero C.lift.group hCap hf
    (wp_lift_geometric_genus W 0 n hs Y hf)

end WP.V5.Spectral.PlanarCutoffs
