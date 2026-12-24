import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCuspPowers

/-! The actual peripheral system of the prescribed parent keeps every
original cusp label and the exact generator from its prescribed child. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CutTree
open WP.V5.Local.WPSource WP.V5.GenuineChildCut GraphSeam
open WP.V5.Local.ConformalWitness.CuspDiskFamily (isParabolicPSL_ne_one)

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}
  (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)

local notation "V[" j "]" => D.cuspVertex j
local notation "R[" i "]" => (pieceReference W₀ D st i)
local notation "U[" i "]" => placedInterior (ρ := ρ) q i
local notation "J" => F.nativeAlgebra q
local notation "H" => GraphSeam.generated (F.nativeAlgebra q)
local notation "act" => componentAction Γ cut

def originalParentCuspGenerator (hDeck : Deck Γ = H) (j : Fin n) : Deck Γ :=
  ⟨placedCuspDeck (ρ := ρ) q j,hDeck.symm ▸
    Subgroup.subset_closure (Or.inl ⟨V[j],F.placedCuspDeck_mem q j⟩)⟩

private theorem placedPieceHom_cusp_label (j : Fin n) (i : Fin D.components) (h : V[j] = i) :
    placedPieceHom (ρ := ρ) q i
      ((R[i]).generator (Fin.cast (congrArg D.boundaryCount h) (prescribedCuspSlot D j))) =
    placedCuspDeck (ρ := ρ) q j := by
  subst i
  rfl

/-- The n original cusps of the prescribed graph are precisely the
primitive unoriented parabolic classes of the actual sewn parent. -/
theorem exists_original_parent_peripheral_system_of_child_atlas
    (hDeck : Deck Γ = H)
    (hConnect : ∀ a b : Fin D.components, ∃ w : Word J a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ChildCuffAtlas ρ) (root : Fin D.components)
    (hs : IsSimpleCut Γ cut) :
    ∃ P : PeripheralSystem Γ n, ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ) q j := by
  classical
  choose chamber hRegion using F.exists_prescribed_chamber_of_child_atlas q Γ cut hDeck hConnect hAxes hAtlas
  let p (j : Fin n) : Deck Γ := F.originalParentCuspGenerator q Γ hDeck j
  have hP (j : Fin n) : IsParabolicPSL (p j : PSL2) := placedCuspDeck_isParabolic q j
  have hFixed_iff (i : Fin D.components) (a : Deck Γ) :
      act a (chamber i) = chamber i ↔ (a : PSL2) ∈ (J).group i := by
    constructor
    · intro ha
      exact (F.translate_prescribed_chamber_label_and_stabilizer q Γ cut hDeck hConnect
        (hRegion i) (hRegion i) a ha).2
    · intro ha
      obtain ⟨z,hz⟩ := componentRegion_nonempty Γ cut (chamber i)
      let P := F.nativeGeometry q
      have hz' : z ∈ P.interior i := by change z ∈ U[i]; rwa [← hRegion i]
      have ha' : (a : PSL2) • z ∈ P.interior i := P.preserves i ⟨a,ha⟩ z hz'
      apply mem_componentStabilizer_of_point Γ cut (chamber i) a z hz
      rwa [hRegion i]
  have hPfix (j : Fin n) : act (p j) (chamber V[j]) = chamber V[j] :=
    (hFixed_iff V[j] (p j)).mpr (F.placedCuspDeck_mem q j)
  have hPunique (j : Fin n) (c : Vertex Γ cut) (h : act (p j) c = c) :
      c = chamber V[j] := by
    obtain ⟨d,_,hd⟩ := parabolic_fixes_unique_native_component Γ cut hs (p j) (hP j)
    exact (hd c h).trans (hd _ (hPfix j)).symm
  refine ⟨⟨p,hP,?_,?_,?_⟩,fun _ => rfl⟩
  · intro j
    refine ⟨fun he => isParabolicPSL_ne_one (hP j) (congrArg Subtype.val he),?_⟩
    intro b m hm he
    have hComm : Commute b (p j) := he ▸ Commute.self_pow b m
    have hAct : Commute (act b) (act (p j)) := hComm.map act
    have hFix : act (p j) (act b (chamber V[j])) = act b (chamber V[j]) := by
      change (act (p j) * act b) (chamber V[j]) = _
      rw [hAct.symm.eq]
      exact congrArg (act b) (hPfix j)
    have hb := (hFixed_iff V[j] b).mp (hPunique j _ hFix)
    rw [← F.placedPieceHom_range q V[j]] at hb
    obtain ⟨a,ha⟩ := hb
    have hx : a ^ m = (R[V[j]]).generator (prescribedCuspSlot D j) := by
      apply placedPieceHom_injective (ρ := ρ) q V[j]
      rw [map_pow,ha]
      exact congrArg Subtype.val he
    exact ((R[V[j]]).primitive (prescribedCuspSlot D j)).2 a m hm hx
  · intro j k hjk
    rintro ⟨b,hE⟩
    have hInvFix : (act (p j)).symm (chamber V[j]) = chamber V[j] := by
      have h := congrArg (act (p j)).symm (hPfix j)
      exact h.symm.trans (Equiv.symm_apply_apply _ _)
    have hMove : act (p k) (act b (chamber V[j])) = act b (chamber V[j]) := by
      rcases hE with hE | hE
      · rw [hE]
        simp only [map_mul,map_inv,Equiv.Perm.mul_apply]
        change act b (act (p j) ((act b).symm (act b (chamber V[j])))) = _
        rw [Equiv.symm_apply_apply,hPfix]
      · rw [hE]
        simp only [map_mul,Equiv.Perm.mul_apply,map_inv]
        change act b ((act (p j)).symm ((act b).symm (act b (chamber V[j])))) = _
        rw [Equiv.symm_apply_apply]
        exact congrArg (act b) hInvFix
    have hTarget := hPunique k _ hMove
    obtain ⟨hv,hb⟩ := F.translate_prescribed_chamber_label_and_stabilizer q Γ cut
      hDeck hConnect (hRegion V[j]) (hRegion V[k]) b hTarget
    rw [← F.placedPieceHom_range q V[j]] at hb
    obtain ⟨a,ha⟩ := hb
    let s := prescribedCuspSlot D j
    let t := Fin.cast (congrArg D.boundaryCount hv.symm) (prescribedCuspSlot D k)
    have hST : s ≠ t := fun h => hjk ((prescribedCuspSlot_injective_at_vertex D hv.symm h.symm).symm)
    have hT : placedPieceHom (ρ := ρ) q V[j] ((R[V[j]]).generator t) = (p k : PSL2) :=
      placedPieceHom_cusp_label q k V[j] hv.symm
    have qInj := placedPieceHom_injective (ρ := ρ) q V[j]
    apply (R[V[j]]).distinct s t hST
    refine ⟨a,?_⟩
    rcases hE with hE | hE
    · left
      apply qInj
      rw [hT,map_mul,map_mul,map_inv,ha]
      exact congrArg Subtype.val hE
    · right
      apply qInj
      rw [hT,map_mul,map_mul,map_inv,map_inv,ha]
      exact congrArg Subtype.val hE
  · intro a
    have h := F.prescribed_parent_parabolic_iff_of_child_atlas q Γ cut hDeck hConnect hAxes hAtlas root hs a
    constructor
    · intro hp
      obtain ⟨j,b,k,hk,hEq⟩ := h.mp hp
      exact ⟨j,b,k,hk,Subtype.ext hEq⟩
    · rintro ⟨j,b,k,hk,hEq⟩
      exact h.mpr ⟨j,b,k,hk,congrArg Subtype.val hEq⟩

theorem exists_original_parent_peripheral_system
    (hDeck : Deck Γ = H)
    (hConnect : ∀ a b : Fin D.components, ∃ w : Word J a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root : Fin D.components)
    (hs : IsSimpleCut Γ cut) :
    ∃ P : PeripheralSystem Γ n, ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ) q j :=
  F.exists_original_parent_peripheral_system_of_child_atlas q Γ cut hDeck hConnect hAxes
    (fun i => hAtlas _ _ _ (ρ i)) root hs

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
