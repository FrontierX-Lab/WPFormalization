import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderClassical
import Papers.WP.Proof.Local.PreassignedCut.AssignedFactory
import Papers.WP.Proof.Local.DisjointCarriers.SewnCoreCoordinates
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspFrontier

/-! The prescribed positive-dimensional complement of the ordinary pants-star
gluing is identified with its actual native chamber on that same surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.DisjointCarriers

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.CoreSL
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Local.Statements WP.V5.Critical.DisjointPants WP.V5.Local.WordLines
open WP.V5.Local.BasedCarrier WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.Spectral.MarkedTwoCuspProof (inverse_axisSet)
open WP.V5.Stage1.LiteralCutTransplant WP.V5.IntrinsicLift WP.V5.CutCoreDictionary WP.V5.ActualCutFibre
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups

universe u v w z
private theorem prescribed_boundary_axis_ambient_trace
    {B : BorderedGeometry.{u,v}} (R : IntrinsicPiece B)
    {Γ : SurfaceGroup} (C : CoreCoordinateRealization R.model.surface Γ)
    (q a : PSL2) (j : Fin R.model.boundaries)
    (hCore : axisSet a ⊆ CoreCover.coreDomain Γ.val.group)
    (hProj : ∀ (x : ℍ) (hx : x ∈ CoreCover.coreDomain Γ.val.group),
      R.point (C.point ⟨projection Γ x,⟨x,hx,rfl⟩⟩) = B.surface.project (q • x))
    (hB : SameBoundaryDeckClass R.model.surface
      ((R.model.curves.representative (R.boundary.curve j)).deck : DeckIsometry)
      (C.coordinate * a * C.coordinate⁻¹)) :
    (fun x : ℍ => B.surface.project (q • x)) '' axisSet a =
      B.curves.trace (R.primitiveProjection (R.boundary.curve j)) := by
  let r := R.model.curves.representative (R.boundary.curve j)
  let b := (sourceDeckEquiv R.model.surface).symm r.deck
  have hb : pslToIsometryHom (b : PSL2) = r.deck.val :=
    congrArg Subtype.val ((sourceDeckEquiv R.model.surface).apply_symm_apply r.deck)
  have hAct (t : ℝ) : (b : PSL2) • r.axis t = r.axis (t + r.period) := by
    change pslToIsometryHom (b : PSL2) (r.axis t) = _
    rw [hb]
    exact r.translates t
  have hbAxis := axisSet_eq_range (b : PSL2) r.axis r.isometry r.period r.period_pos hAct
  obtain ⟨d₀,hd₀⟩ := hB
  let d := (sourceDeckEquiv R.model.surface).symm d₀
  have hd : pslToIsometryHom (d : PSL2) = d₀.val :=
    congrArg Subtype.val ((sourceDeckEquiv R.model.surface).apply_symm_apply d₀)
  have hAxis : axisSet (b : PSL2) =
      (fun z : ℍ => (d : PSL2) • z) '' ((fun z : ℍ => C.coordinate • z) '' axisSet a) := by
    rcases hd₀ with he | he
    · have h : (b : PSL2) = d.val * (C.coordinate * a * C.coordinate⁻¹) * d.val⁻¹ := by
        apply pslToIsometryHom_injective
        simpa only [hb,map_mul,map_inv,hd] using he
      rw [h,conjugate_axisSet,conjugate_axisSet]
    · have h : (b : PSL2) = d.val * (C.coordinate * a * C.coordinate⁻¹)⁻¹ * d.val⁻¹ := by
        apply pslToIsometryHom_injective
        simpa only [hb,map_mul,map_inv,hd] using he
      rw [h,conjugate_axisSet,inverse_axisSet,conjugate_axisSet]
  let I := (fun z : ℍ => C.coordinate • z) '' axisSet a
  have hOldTrace : (R.model.surface.project '' I) = R.model.curves.trace (R.boundary.curve j) := by
    calc
      _ = R.model.surface.project '' ((fun z : ℍ => (d : PSL2) • z) '' I) := by
        symm
        calc
          _ = (R.model.surface.project ∘ fun z : ℍ => (d : PSL2) • z) '' I :=
            image_image R.model.surface.project (fun z : ℍ => (d : PSL2) • z) I
          _ = _ := image_congr fun z hz =>
            sourceDeck_project R.model.surface d (C.domain_eq.symm ▸ (image_mono hCore hz))
      _ = _ := by
        change R.model.surface.project '' ((fun z : ℍ => (d : PSL2) • z) '' I) =
          R.model.surface.project '' range r.axis
        rw [← hbAxis,hAxis]
  calc
    _ = R.point '' (R.model.surface.project '' I) := by
      dsimp only [I]
      rw [image_image,image_image]
      apply image_congr
      intro z hz
      have h := hProj z (hCore hz)
      rw [C.point_projection z (hCore hz)] at h
      exact h.symm
    _ = R.point '' R.model.curves.trace (R.boundary.curve j) := by rw [hOldTrace]
    _ = _ := by
      obtain ⟨phase,reverse,hParam⟩ := R.axis_map (R.boundary.curve j)
      rw [PrimitiveGeometry.trace,PrimitiveGeometry.trace,image_image,← range_comp,← range_comp]
      change range (fun t => R.point (curveParam R.model (R.boundary.curve j) t)) =
        range (curveParam B (R.primitiveProjection (R.boundary.curve j)))
      simp_rw [hParam]
      have hSurj : Function.Surjective (fun t : ℝ => if reverse then phase-t else phase+t) := by
        intro t
        cases reverse
        · exact ⟨t-phase, by simp⟩
        · exact ⟨phase-t, by simp⟩
      apply Set.Subset.antisymm
      · rintro y ⟨t,rfl⟩
        exact mem_range_self _
      · rintro y ⟨t,rfl⟩
        obtain ⟨a,ha⟩ := hSurj t
        exact ⟨a,congrArg (curveParam B (R.primitiveProjection (R.boundary.curve j))) ha⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B₀ : SourceBundle A AC.complete_domain}
  (W₀ : ClassicalWPSource B₀) (D : ClassicalBorderedSlices W₀)
  {g n k : ℕ} (o : PantsStarOrbit T g n k) (hg : 2 ≤ g) (hn : 2*k ≤ n)
  (F : ClassicalFixedBorderPantsSource AC Cuts W₀ D o hg hn)
  (s : PositiveOldLengths k) (τ : MarkedTwists s)
  (Y : G.Moduli g (n-k) (markedComplementLengths hn s))

local notation "p" => F.glue s τ Y
local notation "X" => (p).1
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "l" => chosenSourceLift (B).surface
local notation "κ" => (p).2.val
local notation "hκ" => (p).2.property
local notation "F₀" => physicalCut A X κ
local notation "F₁" => cutClasses (B).surface hc (B).curves l F₀
local notation "hS" => physicalCut_simple A T AC o.val X κ hκ
local notation "hD" => physicalCut_disjoint A T AC o.val X κ hκ
local notation "c" => (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k+1))
local notation "R" => (Cuts.cut o.val X κ hκ).piece c
local notation "hf" => source_lift_finite_area (B).surface hc l
local notation "hsNative" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀ hS
local notation "hdNative" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀ hD

local instance prescribedStarLiftDiscrete : DiscreteTopology (l).group :=
  source_lift_discrete (B).surface l
local instance prescribedStarLiftFree : IsCancelSMul (l).group ℍ :=
  source_lift_free (B).surface l

/-- The arbitrary positive-dimensional complement in the ordinary fixed
pants-star gluing has the full prescribed core coordinates on its native
chamber. The source twist and the old component's physical image are
identified on the same sample. -/
theorem actual_star_prescribed_positive_complement_native :
    let L := markedComplementLengths hn s
    let hs : Stable g (n-k) := by unfold Stable; omega
    let E := W₀.typeData g (n-k) hs
    0 < pantsDimension g (n-k) ∧
    ReadsPhysicalMarkedPantsFN AC W₀ o hg F.adapted s τ p ∧
    ∃ (z : ℍ) (hz : z ∈ cutOpen (l).group F₁),
      ∃ ρ : BorderedWP.MarkedRepresentation E.referencePeripheral L,
        (D.typeSource g (n-k) hs).toOriginal L
          (activeBoundaryLengths_nonneg (show k ≤ n-k by omega) s.val (fun i => (s.property i).le))
          (BorderedWP.toModuli ρ) = Y ∧
        sourceImage B hc l F₁ z = (R).point '' intrinsicInterior (R).model ∧
        Nonempty (CoreCoordinateRealization
          (finiteCutQuotientSurface (l).group hf F₁ hsNative hdNative z hz)
          (BorderedWP.markedImage ρ)) := by
  classical
  dsimp only
  obtain ⟨ρ,C,q,hY,_,hProj,_⟩ := F.same_complement s τ Y
  let Γ : CoreGroup := ⟨BorderedWP.markedImage ρ, ρ.property.core_interior_nonempty⟩
  let a := q * C.coordinate⁻¹
  have hp : ∀ x ∈ (R).model.surface.domain,
      (R).point ((R).model.surface.project x) = (B).surface.project (a • x) := by
    intro x hx
    rw [C.domain_eq] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [← C.point_projection y hy, hProj y hy]
    simp only [a, mul_smul,inv_smul_smul]
  let hReg := B₀.regularity g n (by unfold Stable; omega) X
  obtain ⟨z,hz,hNative,_,hImage,d,hd⟩ := preassigned_native_factory A T AC o.val X κ hκ
    l hReg (Cuts.cut o.val X κ hκ) c a hp Γ C
  let Λ := cutSurface (sourceGroup (B).surface hReg) l F₁ z
  have hG : Λ.val.group.map (MulAut.conj d).toMonoidHom = Γ.val.val.group := by
    change (sourceDeck (finiteCutQuotientSurface (l).group hf F₁ hsNative hdNative z hz)).map
      (MulAut.conj d).toMonoidHom = Γ.val.val.group at hd
    rwa [nativeCut_sourceDeck B hc hReg l F₁ hsNative hdNative z hz] at hd
  have hOne : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by
    ext a
    change 1 * a * (1 : PSL2)⁻¹ = a
    simp
  have hInverse : Γ.val.val.group.map (MulAut.conj d⁻¹).toMonoidHom = Λ.val.group := by
    have he : Γ.val.val.group.map (MulAut.conj 1).toMonoidHom =
        Λ.val.group.map (MulAut.conj d).toMonoidHom := by
      rw [hOne,Subgroup.map_id,hG]
    simpa only [mul_one] using map_conj_cancel _ _ _ _ he
  let Cnative := (nativeCutCoreCoordinates B hc hReg l F₁ hsNative hdNative z hz).preconjugate
    C.geometry d⁻¹ hInverse
  exact ⟨by unfold pantsDimension; omega, F.physical s τ Y, z,hz,ρ,hY,hImage,⟨Cnative⟩⟩

/-- Anchoring the native central chamber in the original marked coordinate
also keeps that exact ambient projection and every original peripheral cusp
label of the prescribed positive-dimensional component. -/
theorem actual_star_prescribed_positive_complement_marked_native :
    let L := markedComplementLengths hn s
    let hs : Stable g (n-k) := by unfold Stable; omega
    let E := W₀.typeData g (n-k) hs
    ReadsPhysicalMarkedPantsFN AC W₀ o hg F.adapted s τ p ∧
    ∃ (z : ℍ) (hz : z ∈ cutOpen (l).group F₁),
      ∃ (ρ : BorderedWP.MarkedRepresentation E.referencePeripheral L)
         (C : CoreCoordinateRealization (R).model.surface (BorderedWP.markedImage ρ))
         (Cn : CoreCoordinateRealization
          (finiteCutQuotientSurface (l).group hf F₁ hsNative hdNative z hz)
          (BorderedWP.markedImage ρ)),
        (D.typeSource g (n-k) hs).toOriginal L
          (activeBoundaryLengths_nonneg (show k ≤ n-k by omega) s.val (fun i => (s.property i).le))
          (BorderedWP.toModuli ρ) = Y ∧
        sourceImage B hc l F₁ z = (R).point '' intrinsicInterior (R).model ∧
        (∀ (x : ℍ) (hx : x ∈ CoreCover.coreDomain (BorderedWP.markedImage ρ).val.group),
          (R).point (C.point ⟨projection (BorderedWP.markedImage ρ) x,⟨x,hx,rfl⟩⟩) =
            (B).surface.project (Cn.coordinate • x)) ∧
        (∀ (i : Fin (n-k)) (j : {j : Fin n // (T.cut o.val).cuspVertex j = c}),
          (Fintype.equivFin ((T.cut o.val).Boundary c)).symm
              (pantsStarActualComplementLabels T o hn i) = Sum.inl j →
          let parent := W₀.typeData g n (by unfold Stable; omega)
          SameBoundaryDeckClass (B).surface
            (pslToIsometryHom ((parent.sourceCusps X).peripheral.generator j.val : PSL2))
            (Cn.coordinate * ρ.val.hom (E.referencePeripheral.generator i) * Cn.coordinate⁻¹)) ∧
        ∀ i : Fin k,
          let j := Fin.castLE (show k ≤ n-k by omega) i
          (fun x : ℍ => (B).surface.project (Cn.coordinate • x)) ''
            axisSet (ρ.val.hom (E.referencePeripheral.generator j)) =
            (B).curves.trace (A.primitiveEquiv g n X (κ i)) := by
  classical
  dsimp only
  obtain ⟨ρ,C,q,hY,hCuff,hProj,hCusp⟩ := F.same_complement s τ Y
  let Γ := BorderedWP.markedImage ρ
  let a := q * C.coordinate⁻¹
  have hp : ∀ x ∈ (R).model.surface.domain,
      (R).point ((R).model.surface.project x) = (B).surface.project (a • x) := by
    intro x hx
    rw [C.domain_eq] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [← C.point_projection y hy, hProj y hy]
    simp only [a, mul_smul,inv_smul_smul]
  obtain ⟨v,hv⟩ := ρ.property.core_interior_nonempty
  let w := C.coordinate • v
  have hw : w ∈ interior (R).model.surface.domain := by
    rw [C.domain_eq]
    exact (IsometryEquiv.constSMul C.coordinate).toHomeomorph.isOpenMap.image_interior_subset
      _ ⟨v,hv,rfl⟩
  obtain ⟨hz,hImage⟩ := preassigned_sourceImage A T AC o.val X κ hκ l
    (Cuts.cut o.val X κ hκ) c a hp w hw
  let z := a • w
  let Q := WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hc l F₀ hS hD z hz
  have hzI : z ∈ interior Q.model.surface.domain := by
    change z ∈ interior (pieceDomain (l).group F₁ z)
    rw [pieceDomain_interior_eq_component (l).group F₁ z hz]
    exact mem_cutComponent (l).group F₁ z hz
  have hQProj : ∀ x ∈ Q.model.surface.domain,
      Q.point (Q.model.surface.project x) = (B).surface.project ((1 : PSL2) • x) := by
    intro x hx
    rw [one_smul]
    exact WP.V5.Stage1.CorePI1.sourceCutPoint_project B hc l F₁ hsNative hdNative z hz x hx
  have hQImage : Q.point '' intrinsicInterior Q.model = (R).point '' intrinsicInterior (R).model := by
    dsimp only [Q, WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece]
    rw [WP.V5.Stage1.IntrinsicULift.sourcePiece_image,image_image]
    exact (sourcePoint_image_interior B hc l F₁ hsNative hdNative z hz).trans hImage
  have hEq : liftedInterior B Q 1 = liftedInterior B R a := by
    rw [liftedInterior_eq_component B hc Q 1 hQProj z hzI, one_smul, hQImage,
      liftedInterior_eq_component B hc R a hp w hw]
  have he := le_antisymm
    (native_maps_le_of_liftedInterior_subset B hc Q R 1 a ⟨z,hzI⟩ hQProj hp hEq.le)
    (native_maps_le_of_liftedInterior_subset B hc R Q a 1 ⟨w,hw⟩ hp hQProj hEq.symm.le)
  let hReg := B₀.regularity g n (by unfold Stable; omega) X
  let Λ := cutSurface (sourceGroup (B).surface hReg) l F₁ z
  have hQGroup : sourceDeck Q.model.surface = Λ.val.group :=
    nativeCut_sourceDeck B hc hReg l F₁ hsNative hdNative z hz
  have ha : a * C.coordinate = q := by
    dsimp only [a]
    group
  have hOne : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by
    ext b
    change 1 * b * (1 : PSL2)⁻¹ = b
    simp
  rw [hQGroup, WP.V5.ActualCutFibres.sourceDeck_eq_of_core _ Γ C, map_conj_comp,
    hOne,Subgroup.map_id,ha] at he
  let Cn := (nativeCutCoreCoordinates B hc hReg l F₁ hsNative hdNative z hz).preconjugate
    C.geometry q he.symm
  have hCoord : Cn.coordinate = q := by
    change 1 * q = q
    exact one_mul _
  refine ⟨F.physical s τ Y,z,hz,ρ,C,Cn,hY,hImage,
    fun x hx => hCoord.symm ▸ hProj x hx,
    (fun i j hij => hCoord.symm ▸ hCusp i j hij),?_⟩
  intro i
  let j := Fin.castLE (show k ≤ n-k by omega) i
  have hL : 0 < markedComplementLengths hn s j := by
    simpa only [j,activeBoundaryLengths_apply] using s.property i
  have hCore := (ρ.property.boundary_frontier j hL).trans
    (CoreCover.coreDomain_closed Γ.val.group).frontier_subset
  obtain ⟨b,hb,hWall⟩ := hCuff i
  rw [hCoord]
  have hTrace := prescribed_boundary_axis_ambient_trace R C q _ b hCore hProj hWall
  rw [(Cuts.cut o.val X κ hκ).boundary_eq c b, hb] at hTrace
  exact hTrace

end WP.V5.Stage1.DisjointCarriers
