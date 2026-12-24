import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeSyncEvents
import Papers.WP.Proof.RandomGeometry.V5Dense.NativePlanarLengthPoints
import Papers.WP.Proof.RandomGeometry.GeneralPlanarTuplePartition

/-! Equality of the per-type physical cap counts on the Q.5 good event. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison
open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.V5.DenseCapCount

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
  (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)
local notation "B" => A.model g n X
local notation "ell" => chosenSourceLift (BorderedGeometry.surface B)
local notation "hc" => AC.complete_domain g n X
local notation "D" σ:max => descriptor B hc ell (β X) σ
local notation "U" W:max k:max => NativePlanarStarCandidates A AC.complete_domain T β W X (fun _ : Fin 1 => k)

/-- Only the cutoff certificate changes when the old projection and the
    genuine native singleton have the very same primitive waist. -/
private theorem same_waist_singleton_descriptor {L δ : ℝ} (σ : Window B 1 L) (hL : L ≤ δ)
    (γ : H.Primitive g n X) (hγ : H.simple γ) (hδ : H.length γ ≤ δ)
    (hwaist : σ.val 0 = A.primitiveEquiv g n X γ) :
    (D σ) = (D (ambientSingletonWaistWindow A T AC X γ hγ δ hδ)) := by
  let σ' : Window B 1 δ := ⟨σ.val,σ.property.1,σ.property.2.1,σ.property.2.2.1,
    fun i => (σ.property.2.2.2 i).trans hL⟩
  have hEq : σ' = ambientSingletonWaistWindow A T AC X γ hγ δ hδ := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.eq_zero _
    subst i
    exact hwaist
  calc
    _ = D σ' := rfl
    _ = _ := congrArg (fun τ : Window B 1 δ => D τ) hEq

/-- Each original primitive in a fixed small-cap type appears once in both
    finite counts. The correspondence preserves the physical waist. -/
theorem native_pruning_singleton_type_count_eq (hg : 1 ≤ g) {L δ : ℝ} (hL : L ≤ δ)
    (hAgree : PhysicalShortWaistTypeAgreement A T AC X (β X) δ) (k : ℕ) :
    Fintype.card (U L k) = H.planarCount X k L := by
  let e := A.primitiveEquiv g n X
  let V := ↥(H.shortPlanar X k L)
  have hRead (s : U L k) : e.symm (s.2.val.val 0) ∈ H.shortPlanar X k L := by
    let γ := e.symm (s.2.val.val 0)
    have hγL : H.length γ ≤ L := by
      rw [← A.length_eq g n X γ,show A.primitiveEquiv g n X γ = s.2.val.val 0 from e.apply_symm_apply _]
      exact s.2.val.property.2.2.2 0
    obtain ⟨S₀,S₁,hγ,hOld,_,_,hMatch⟩ := hAgree γ (hγL.trans hL)
    let F := generalPlanarOrbitLabel T s.1
    let I := (generalPlanarOrbitLabelIso T s.1).trans s.2.property.some.symm
    have hS : (D s.2.val).PlanarSide 0 (F.labelSet 0) :=
      (I.planarSide 0 _).mp (generalPlanarStarCut_planarSide g n 1 (fun _ => k) F 0)
    rw [same_waist_singleton_descriptor A T AC X β s.2.val hL γ hγ
      (hγL.trans hL) (e.apply_symm_apply _).symm] at hS
    exact (H.mem_shortPlanar X k L γ).mpr ⟨hγL,S₀,hOld,(hMatch _ hS).trans (F.labelSet_card 0)⟩
  let f : U L k → V := fun s => ⟨e.symm (s.2.val.val 0),hRead s⟩
  have hInj : Function.Injective f := by
    intro x y h
    exact native_one_waist_candidate_injective A AC.complete_domain T β L X k
      (e.symm.injective (congrArg Subtype.val h))
  have hSurj : Function.Surjective f := by
    rintro ⟨γ,hγ⟩
    obtain ⟨hγL,S,hS,hk⟩ := (H.mem_shortPlanar X k L γ).mp hγ
    obtain ⟨S₀,S₁,hγs,hOld,hSame,hNative,_⟩ := hAgree γ (hγL.trans hL)
    have hEq : S = S₀ := Option.some.inj (hS.symm.trans hOld)
    have hN : S₁.card = k := hSame.symm.trans (hEq ▸ hk)
    let σ := ambientSingletonWaistWindow A T AC X γ hγs L hγL
    have hDesc : (D σ).PlanarSide 0 S₁ := hNative
    obtain ⟨o,hI,_⟩ := exists_unique_catalogue A T AC.complete_domain X (β X) σ
    let p : GeneralPlanarOrbit T g n 1 (fun _ => k) := ⟨o,fun i => Fin.eq_zero i ▸
      ⟨S₁,(hI.some.planarSide 0 S₁).mp hDesc,hN⟩⟩
    obtain ⟨q,hq⟩ := generalPlanar_single_star_surjective H T hg (fun _ => k) p
    have hq' : q.val = o := congrArg Subtype.val hq
    have I : Nonempty ((D σ).Isomorphism (T.cut q.val)) := hq'.symm ▸ hI
    let x : U L k := ⟨q,σ,I⟩
    exact ⟨x,Subtype.ext (e.symm_apply_apply γ)⟩
  rw [Fintype.card_congr (Equiv.ofBijective f ⟨hInj,hSurj⟩),H.planarCount_eq_card]
  exact Fintype.card_coe _

end WP.V5.Stage1.PruningCapScoreComparison
