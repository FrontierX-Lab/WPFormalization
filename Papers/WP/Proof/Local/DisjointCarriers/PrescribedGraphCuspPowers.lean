import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCuspSlots
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCuspUniqueness
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphChamberOrbits

/-! Every parent parabolic is an actual conjugate of a power of an
original labelled cusp generator from the same prescribed pieces. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CutTree
open WP.V5.Local.WPSource WP.V5.GenuineChildCut GraphSeam
open WP.V5.Local.ConformalWitness.CuspDiskFamily (isParabolicPSL_conjugate_iff)

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}
  (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)

local notation "V[" j "]" => D.cuspVertex j
local notation "R[" i "]" => (pieceReference W₀ D st i)
local notation "J" => F.nativeAlgebra q
local notation "H" => GraphSeam.generated (F.nativeAlgebra q)

/-- The actual child reference representation in the sewn plane. -/
def placedPieceHom (i : Fin D.components) :
    Deck ((W₀.typeData (D.genus i) (D.boundaryCount i) (st i)).reference).val →* PSL2 :=
  (MulAut.conj (q i)).toMonoidHom.comp (ρ i).val.hom

theorem placedPieceHom_injective (i : Fin D.components) :
    Function.Injective (placedPieceHom (ρ := ρ) q i) :=
  (MulAut.conj (q i)).injective.comp (ρ i).property.faithful

theorem placedPieceHom_range (i : Fin D.components) :
    (placedPieceHom (ρ := ρ) q i).range = (J).group i := by
  rw [placedPieceHom,MonoidHom.range_comp]
  rfl

theorem parabolic_placedCuspDeck_power (j : Fin n) (k : ℤ) (hk : k ≠ 0) :
    IsParabolicPSL ((placedCuspDeck (ρ := ρ) q j) ^ k) := by
  let v := V[j]
  let i := prescribedCuspSlot D j
  let g := (R[v]).generator i
  change IsParabolicPSL ((placedPieceHom (ρ := ρ) q v g) ^ k)
  rw [← map_zpow]
  apply (isParabolicPSL_conjugate_iff (q v) _).mpr
  exact ((ρ v).property.cusps (g ^ k)).mpr
    ⟨i,1,k,prescribedCuspSlot_length D x j,hk,by simp [g]⟩

variable (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)

theorem prescribed_parent_parabolic_iff_of_child_atlas (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ w : Word J a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ChildCuffAtlas ρ) (root : Fin D.components)
    (hs : IsSimpleCut Γ cut) (p : Deck Γ) :
    IsParabolicPSL (p : PSL2) ↔
      ∃ (j : Fin n) (a : Deck Γ) (m : ℤ), m ≠ 0 ∧
        (p : PSL2) = (a : PSL2) * (placedCuspDeck (ρ := ρ) q j) ^ m * (a : PSL2)⁻¹ := by
  constructor
  · intro hp
    obtain ⟨c,hC,_⟩ := parabolic_fixes_unique_native_component Γ cut hs p hp
    obtain ⟨v,a,b,hRegion,hMove⟩ :=
      F.exists_translate_prescribed_chamber_of_child_atlas q Γ cut hDeck hConnect hAxes hAtlas root c
    let d : Deck Γ := a⁻¹ * p * a
    have hFixed : componentAction Γ cut d b = b := by
      change componentAction Γ cut (a⁻¹ * p * a) b = b
      simp only [map_mul,map_inv,Equiv.Perm.mul_apply,hMove,hC]
      rw [← hMove]
      exact Equiv.symm_apply_apply _ _
    have hMem := (F.translate_prescribed_chamber_label_and_stabilizer q Γ cut
      hDeck hConnect hRegion hRegion d hFixed).2
    rw [← F.placedPieceHom_range q v] at hMem
    obtain ⟨b₀,hb₀⟩ := hMem
    have hPar : IsParabolicPSL ((ρ v).val.hom b₀) := by
      apply (isParabolicPSL_conjugate_iff (q v) _).mp
      change IsParabolicPSL (placedPieceHom (ρ := ρ) q v b₀)
      rw [hb₀]
      change IsParabolicPSL ((a : PSL2)⁻¹ * (p : PSL2) * (a : PSL2))
      simpa only [inv_inv] using
        (isParabolicPSL_conjugate_iff (a : PSL2)⁻¹ (p : PSL2)).mpr hp
    obtain ⟨s,k,m,hZero,hm,hWord⟩ := ((ρ v).property.cusps b₀).mp hPar
    obtain ⟨j,hV,hSlot⟩ := exists_prescribedCuspSlot_of_zero D x hZero
    subst v
    have hSlot' : prescribedCuspSlot D j = s := hSlot
    subst s
    let e : Deck Γ := ⟨placedPieceHom (ρ := ρ) q V[j] k,by
      rw [hDeck]
      apply Subgroup.subset_closure
      left
      refine ⟨V[j],?_⟩
      rw [← F.placedPieceHom_range q V[j]]
      exact ⟨k,rfl⟩⟩
    have hVal : (d : PSL2) = (e : PSL2) * (placedCuspDeck (ρ := ρ) q j) ^ m * (e : PSL2)⁻¹ := by
      rw [← hb₀,hWord,map_mul,map_mul,map_zpow,map_inv]
      rfl
    refine ⟨j,a*e,m,hm,?_⟩
    change (p : PSL2) = ((a : PSL2)*(e : PSL2)) *
      (placedCuspDeck (ρ := ρ) q j) ^ m * ((a : PSL2)*(e : PSL2))⁻¹
    rw [show (p : PSL2) = (a : PSL2)*(d : PSL2)*(a : PSL2)⁻¹ by dsimp [d]; group,hVal]
    group
  · rintro ⟨j,a,k,hk,hp⟩
    rw [hp]
    exact (isParabolicPSL_conjugate_iff _ _).mpr (parabolic_placedCuspDeck_power q j k hk)

theorem prescribed_parent_parabolic_iff (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ w : Word J a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root : Fin D.components)
    (hs : IsSimpleCut Γ cut) (p : Deck Γ) :
    IsParabolicPSL (p : PSL2) ↔
      ∃ (j : Fin n) (a : Deck Γ) (m : ℤ), m ≠ 0 ∧
        (p : PSL2) = (a : PSL2) * (placedCuspDeck (ρ := ρ) q j) ^ m * (a : PSL2)⁻¹ :=
  F.prescribed_parent_parabolic_iff_of_child_atlas q Γ cut hDeck hConnect hAxes
    (fun i => hAtlas _ _ _ (ρ i)) root hs p

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
