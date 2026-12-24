import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.MixedCapMarking
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalWaistSides
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeSideReconstruction
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea

/-! The literal mixed Fricke point is read on the same native
waist-side subgroup used by the local Borel screens. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise ENNReal
namespace WP.V5.Local.ConformalWitness.FiniteCuspCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.ActualCutFibres WP.V5.ActualCutFibre
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology.StandardOrientable WP.V5.Local.WordGraphBorel
open WP.V5.Local.BasedCarrier WP.V5.Local.WindowGroup WP.V5.Local.WPSource
open WP.External WP.External.HyperbolicPacking

local notation "SLOrbit" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "slProjection" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "slArea" => WP.Geometry.HyperbolicModel.OrbitSurface.area

private theorem grouped_state_eq_of_same_real_lift {G H : SurfaceGroup}
    (lG : SL2Lift (Deck G)) (lH : SL2Lift (Deck H)) (h : lG.group = lH.group) : G = H := by
  let f := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  have hMap (K : SurfaceGroup) (l : SL2Lift (Deck K)) : l.group.map f = K.val.group := by
    ext a
    constructor
    · rintro ⟨A,hA,rfl⟩
      change (QuotientGroup.mk A : PSL2) ∈ K.val.group
      rw [l.projects (⟨A,hA⟩ : l.group)]
      exact (l.equivalence ⟨A,hA⟩).property
    · intro ha
      let A := l.equivalence.symm (⟨a,ha⟩ : Deck K)
      refine ⟨A,A.property,?_⟩
      change (QuotientGroup.mk (A : SL(2, ℝ)) : PSL2) = a
      rw [l.projects,MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply states_eq_of_groups_eq
  rw [←hMap G lG,←hMap H lH,h]

/-- Identify the original SL cut lift with the same native waist subgroup,
keeping the coherent real matrices inherited from the ambient lift. -/
private theorem cutSurface_singleton_eq_waistSide
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (c : Classes.Primitive l.group)
    (hTrace : Classes.trace l.group c = slProjection l.group '' axisSet p.val.1.2) :
    cutSurface p.val.1.1 l {c} p.val.2 = waistSideGroup p := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  let F : Finset (Classes.Primitive l.group) := {c}
  have hTC : cutTrace l.group F = Classes.trace l.group c := by ext w; simp [cutTrace,F]
  have hOp : cutOpen l.group F = (translatedAxis Γ a)ᶜ := by
    ext w
    change w ∉ slProjection l.group ⁻¹' cutTrace l.group F ↔ w ∉ translatedAxis Γ a
    rw [hTC]
    exact projection_avoids_original_trace_iff Γ l a c hTrace w
  have hCom : cutComponent l.group F x = waistLiftSide p := by
    change connectedComponentIn (cutOpen l.group F) x =
      connectedComponentIn (translatedAxis Γ a)ᶜ x
    rw [hOp]
  have hSmul (b : l.group) : b • waistLiftSide p = l.equivalence b • waistLiftSide p := by
    ext w
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem, ← map_inv]
    change ((b⁻¹ : l.group) : SL(2, ℝ)) • w ∈ waistLiftSide p ↔
      (l.equivalence b⁻¹ : PSL2) • w ∈ waistLiftSide p
    rw [lift_action (Deck Γ) l b⁻¹]
  apply Subtype.ext
  apply states_eq_of_groups_eq
  ext b
  change b ∈ (cutStabilizer Γ l F x).map Γ.val.group.subtype ↔ b ∈ waistSideStabilizer p
  constructor
  · rintro ⟨q,⟨d,hd,rfl⟩,rfl⟩
    refine ⟨l.equivalence d,?_,rfl⟩
    change l.equivalence d • waistLiftSide p = waistLiftSide p
    rw [← hSmul,← hCom]
    exact hd
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨d,rfl⟩ := l.equivalence.surjective q
    refine ⟨l.equivalence d,⟨d,?_,rfl⟩,rfl⟩
    change d • cutComponent l.group F x = cutComponent l.group F x
    rw [hCom,hSmul]
    exact hq

/-- The inherited original cut group and the group of the actual native
waist side agree before taking any quotient by change of frame. -/
theorem actual_singleton_cutSurface_eq_waistSide
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (c : Classes.Primitive l.group)
    (hTrace : Classes.trace l.group c = slProjection l.group '' axisSet p.val.1.2) :
    cutSurface p.val.1.1 l {c} p.val.2 = waistSideGroup p :=
  cutSurface_singleton_eq_waistSide p l c hTrace

private theorem original_cut_data_of_native_finite_planar_side
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (c : Classes.Primitive l.group)
    (hTrace : Classes.trace l.group c = slProjection l.group '' axisSet p.val.1.2)
    (hInfinite : area p.val.1.1 univ = ⊤)
    (hFinite : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ≠ ⊤)
    (hPlan : ∀ (Z : Set (OrbitSurface p.val.1.1)), IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0) :
    slProjection l.group p.val.2 ∉ Classes.trace l.group c ∧ slArea l.group univ = ⊤ ∧
      slArea l.group (connectedComponentIn (Classes.trace l.group c)ᶜ
        (slProjection l.group p.val.2)) ≠ ⊤ ∧
      (∀ (U : Set (SLOrbit l.group)), IsCompact U →
        ∀ (D : Set U) (g m : ℕ), Nonempty (PairModel U D g m) → g = 0) := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  have hx := (projection_avoids_original_trace_iff Γ l a c hTrace x).mpr p.property.2.2
  have hAi : slArea l.group univ = ⊤ := (actual_lift_total_area Γ l).trans hInfinite
  have hAF : slArea l.group (connectedComponentIn (Classes.trace l.group c)ᶜ
      (slProjection l.group x)) ≠ ⊤ := by
    rw [← original_waist_open_side_area Γ l a c hTrace x hx,
      ← waistOpenSideArea_eq_area Γ l a p.property.1 p.property.2.1 x]
    exact hFinite
  have hPl (U : Set (SLOrbit l.group)) (hU : IsCompact U)
      (D : Set U) (g m : ℕ) (hD : Nonempty (PairModel U D g m)) : g = 0 := by
    let e := liftHomeomorph Γ l
    let f := e.image U
    obtain ⟨E⟩ := hD
    exact hPlan (e '' U) (hU.image e.continuous) (f.symm ⁻¹' D) g m
      ⟨⟨f.symm.trans E.homeomorph,fun q => E.mem_boundary_iff (f.symm q)⟩⟩
  exact ⟨hx,hAi,hAF,hPl⟩

/-- An arbitrary genuine finite planar side of the original infinite-area
surface lies in the actual mixed Fricke locus. Its last length coordinate
is the original waist length and the side group is the exact Borel-screen group. -/
theorem native_finite_planar_waist_in_mixed_fricke_locus
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (c : Classes.Primitive l.group)
    (hTrace : Classes.trace l.group c = slProjection l.group '' axisSet p.val.1.2)
    (hSimple : let _ := lift_discrete (Deck p.val.1.1) l
      let _ := native_free_of_torsionFree (Deck p.val.1.1) p.val.1.1.property.2
      let _ := lift_free (Deck p.val.1.1) l
      InjOn (slProjection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)))
    (hLen : Classes.length l.group c = pslWaistLength p.val.1.2)
    (hInfinite : area p.val.1.1 univ = ⊤)
    (hFinite : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ≠ ⊤)
    (hPlan : ∀ (Z : Set (OrbitSurface p.val.1.1)), IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0)
    {k : ℕ} (hK : Nat.card (ParabolicCuspClass (pieceGroup l.group {c} p.val.2)) = k)
    {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val (k+1)) (pants : ReferencePants R P 0) :
    ∃ ρ : TotalRepresentation P (oneWaistFace k),
      totalImageState P ρ = (waistSideGroup p).val ∧
        ρ.val.1.val (Fin.natAdd k (0 : Fin 1)) = pslWaistLength p.val.1.2 ∧
        (∀ m, hasAtLeastCuspClasses (waistSideGroup p) m ↔ m ≤ k) := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  let F : Finset (Classes.Primitive l.group) := {c}
  let := lift_discrete (Deck Γ) l
  let := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := lift_free (Deck Γ) l
  obtain ⟨hx,hAi,hAF,hPl⟩ :=
    original_cut_data_of_native_finite_planar_side p l c hTrace hInfinite hFinite hPlan
  obtain ⟨G,lG,ρ,hLift,hρ,hLength,hCusp⟩ := actual_finite_planar_waist_in_mixed_fricke_locus
    l.group c x hx hSimple hAi hAF hPl hK P pants
  let G₀ := cutSurface Γ l F x
  let l₀ := cutLift Γ l F x
  have hG : G = G₀ := grouped_state_eq_of_same_real_lift lG l₀
    (hLift.trans (cutLift_group Γ l F x).symm)
  have hSide : G = waistSideGroup p := hG.trans (cutSurface_singleton_eq_waistSide p l c hTrace)
  exact ⟨ρ,hρ.trans (congrArg Subtype.val hSide),hLength.trans hLen,hSide ▸ hCusp⟩

section OriginalWPReference

universe u v w
variable {Pψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Pψ}
  {J : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization J}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}

/-- Every native simple waist with a finite planar side has its literal
marked point in the fixed-type family used by the original WP proof. -/
theorem native_finite_planar_cap_wp_fricke_point (W0 : ClassicalWPSource B)
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hPrim : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (hInfinite : area p.val.1.1 univ = ⊤)
    (hFinite : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ≠ ⊤)
    (hPlan : ∀ (Z : Set (OrbitSurface p.val.1.1)), IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0) :
    ∃ (k : ℕ) (hStable : WP.Stable 0 (k+1)), 2 ≤ k ∧
      waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 = ENNReal.ofReal (2 * Real.pi * ((k : ℝ)-1)) ∧
      hasAtLeastCuspClasses (waistSideGroup p) k ∧
      ¬ hasAtLeastCuspClasses (waistSideGroup p) (k+1) ∧
      (∃ c : Classes.Primitive l.group,
        Classes.trace l.group c = slProjection l.group '' axisSet p.val.1.2 ∧
          Nat.card (ParabolicCuspClass (pieceGroup l.group {c} p.val.2)) = k) ∧
      let reference := W0.typeData 0 (k+1) hStable
      ∃ ρ : TotalRepresentation reference.referencePeripheral (oneWaistFace k),
        totalImageState reference.referencePeripheral ρ = (waistSideGroup p).val ∧
          ρ.val.1.val (Fin.natAdd k (0 : Fin 1)) = pslWaistLength p.val.1.2 := by
  let Γ := p.val.1.1
  let := lift_discrete (Deck Γ) l
  let := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := lift_free (Deck Γ) l
  obtain ⟨c,hTrace,hs,hL,_⟩ :=
    exists_SL_class_of_native_simple_waist Γ l p.val.1.2 hPrim p.property.2.1 hSimple
  obtain ⟨hx,hAi,hAF,hPl⟩ :=
    original_cut_data_of_native_finite_planar_side p l c hTrace hInfinite hFinite hPlan
  let k := Nat.card (ParabolicCuspClass (pieceGroup l.group {c} p.val.2))
  obtain ⟨hArea,hk⟩ := actual_finite_planar_waist_cap_area_and_cusp_count
    l.group c p.val.2 hx hs hAi hAF hPl
  have hExact : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 =
      ENNReal.ofReal (2 * Real.pi * ((k : ℝ)-1)) := by
    rw [waistOpenSideArea_eq_area Γ l p.val.1.2 p.property.1 p.property.2.1 p.val.2,
      original_waist_open_side_area Γ l p.val.1.2 c hTrace p.val.2 hx,← hArea,
      ENNReal.ofReal_toReal hAF]
  have hStable : WP.Stable 0 (k+1) := by
    unfold WP.Stable
    omega
  let reference := W0.typeData 0 (k+1) hStable
  obtain ⟨ρ,hρ,hLength,hCusp⟩ :=
    native_finite_planar_waist_in_mixed_fricke_locus p l c hTrace hs hL hInfinite hFinite hPlan
      rfl reference.referencePeripheral reference.pants
  exact ⟨k,hStable,hk,hExact,(hCusp k).mpr le_rfl,
    fun h => Nat.not_succ_le_self k ((hCusp (k+1)).mp h),
    ⟨c,hTrace,rfl⟩,ρ,hρ,hLength⟩

end OriginalWPReference

end WP.V5.Local.ConformalWitness.FiniteCuspCap
