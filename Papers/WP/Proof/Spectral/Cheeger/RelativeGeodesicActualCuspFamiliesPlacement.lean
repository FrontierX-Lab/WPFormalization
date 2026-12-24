import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspClassFamily

/-! Simultaneous placement in a finite set of actual distinct cusps. -/

noncomputable section
set_option autoImplicit false
open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

set_option maxHeartbeats 2300000 in
-- The induction uses dependent indices for all curves in the original finite family.
include hz in
/-- One compact actual motion places all contours of each primitive cusp
on distinct physical horocycles while preserving already placed classes. -/
theorem exists_actual_cusp_families_placement {m : ℕ} (n : Fin m → ℕ)
    (γ : Fin m → Γ) (hγ : ∀ j, γ j ∈ primitiveParabolics Γ)
    (P : Fin m → SL(2, ℝ)) (L : Fin m → ℝ) (hL : ∀ j, 0 < L j)
    (hForm : ∀ j, inFrame (P j) (γ j).val = unipotent (L j) ∨
      inFrame (P j) (γ j).val = -unipotent (L j))
    (e : ℝ) (he : 0 < e) (heSmall : e < 1 / 4)
    (hRegion : ∀ j, cuspRegion Γ e (γ j) ⊆ interior (imageDomain Γ C))
    (q : (j : Fin m) → Fin (n j) → ℝ → ℍ)
    (hq : ∀ j i, ContDiff ℝ ∞ (fun t => (q j i t : ℂ)))
    (hReg : ∀ j i t, deriv (fun s => (q j i s : ℂ)) t ≠ 0)
    (hSimple : ∀ j i, InjOn (π ∘ q j i) (Ico (0 : ℝ) 1))
    (hDeck : ∀ j i t, q j i (t + 1) = γ j • q j i t)
    (hInside : ∀ j i t, π (q j i t) ∈ interior (imageDomain Γ C))
    (hOld : Pairwise (fun a b : (Σ j : Fin m, Fin (n j)) =>
      Disjoint (range (π ∘ q a.1 a.2)) (range (π ∘ q b.1 b.2))))
    (hClasses : Pairwise (fun j l => ∀ a : Γ,
      ((a⁻¹ * γ l * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ j : SL(2, ℝ))))
    : ∃ (A : CompactCutIsotopy Γ C) (r : (j : Fin m) → Fin (n j) → ℝ),
      (∀ j, Injective (r j)) ∧ (∀ j i, r j i < -cuspCutHeight (L j) e) ∧
      ∀ j i, range (fun t : ℝ => A.coverLift (1,q j i t)) =
        range (fun s : ℝ => originalCuspChartPoint (P j) true (r j i) s) := by
  classical
  let rail (j : Fin m) (r s : ℝ) := originalCuspChartPoint (P j) true r s
  let Allowed (j : Fin m) := Iio (-cuspCutHeight (L j) e)
  let move (A : CompactCutIsotopy Γ C) (j : Fin m) (i : Fin (n j)) (t : ℝ) :=
    A.coverLift (1,q j i t)
  let Ready (k : ℕ) (A : CompactCutIsotopy Γ C) (r : (j : Fin m) → Fin (n j) → ℝ) :=
    (∀ j : Fin m, j.val < k → Injective (r j)) ∧
      ∀ (j : Fin m) (i : Fin (n j)), j.val < k →
        r j i ∈ Allowed j ∧ range (move A j i) = range (rail j (r j i))
  have hReady : ∀ k : ℕ, k ≤ m → ∃ (A : CompactCutIsotopy Γ C)
      (r : (j : Fin m) → Fin (n j) → ℝ), Ready k A r := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨CompactCutIsotopy.identity,(fun _ _ => 0),
        fun j hj => (Nat.not_lt_zero j.val hj).elim,fun j _ hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ k ih =>
      intro hkm
      obtain ⟨A,r,hInject,hPlaced⟩ := ih (Nat.le_of_succ_le hkm)
      let j : Fin m := ⟨k,Nat.lt_of_succ_le hkm⟩
      let p := move A
      have hpData (l : Fin m) (i : Fin (n l)) :=
        A.regular_endpoint_coverLift (q l i) (hq l i) (hReg l i)
      have hp (l : Fin m) (i : Fin (n l)) : ContDiff ℝ ∞ (fun t => (p l i t : ℂ)) := (hpData l i).1
      have hpReg (l : Fin m) (i : Fin (n l)) : ∀ t, deriv (fun s => (p l i s : ℂ)) t ≠ 0 :=
        (hpData l i).2.1
      have hpSimple (l : Fin m) (i : Fin (n l)) : InjOn (π ∘ p l i) (Ico (0 : ℝ) 1) :=
        (hpData l i).2.2 _ (hSimple l i)
      have hpDeck (l : Fin m) (i : Fin (n l)) (t : ℝ) : p l i (t + 1) = γ l • p l i t := by
        change A.coverLift (1,q l i (t + 1)) = _
        rw [hDeck,A.coverLift_smul]
      have hpProj (l : Fin m) (i : Fin (n l)) (t : ℝ) :
          π (p l i t) = A.map 1 (π (q l i t)) := A.coverLift_projected 1 (q l i t)
      have hpInside (l : Fin m) (i : Fin (n l)) (t : ℝ) :
          π (p l i t) ∈ interior (imageDomain Γ C) := by
        rw [hpProj]
        exact A.mapsTo_actual_cut_interior 1 (hInside l i t)
      have hpImage (l : Fin m) (i : Fin (n l)) :
          range (π ∘ p l i) = A.map 1 '' range (π ∘ q l i) := by
        rw [← range_comp]
        exact congrArg range (funext (hpProj l i))
      have hPair : Pairwise (fun a b : (Σ l : Fin m, Fin (n l)) =>
          Disjoint (range (π ∘ p a.1 a.2)) (range (π ∘ p b.1 b.2))) := by
        intro a b hab
        rw [hpImage,hpImage]
        exact disjoint_image_of_injective (A.map 1).injective (hOld hab)
      let Prior := {a : (Σ l : Fin m, Fin (n l)) // a.1.val < k}
      let cls (a : Prior) := a.val.1
      let sub (a : Prior) := a.val.2
      have hCont (a : Prior) : Continuous (p (cls a) (sub a)) :=
        UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (hp (cls a) (sub a)).continuous
      let fixed (a : Prior) := closedLoop_of_periodic_lift (p (cls a) (sub a)) (hCont a)
        (γ (cls a)) (hpDeck (cls a) (sub a))
      let fixedLift (a : Prior) : C(unitInterval, ℍ) :=
        ⟨fun t => p (cls a) (sub a) t.val,(hCont a).comp continuous_subtype_val⟩
      have hEnd (a : Prior) : fixedLift a 1 = (γ (cls a) : SL(2, ℝ)) • fixedLift a 0 := by
        change p (cls a) (sub a) 1 = γ (cls a) • p (cls a) (sub a) 0
        simpa only [zero_add] using hpDeck (cls a) (sub a) 0
      have hNonNull (a : Prior) : basedClass (fixed a) ≠ 1 :=
        WP.V5.Local.ConformalWitness.AnnulusTail.nonidentity_endpoint_basedClass_ne_one
          Γ (fixed a) (fixedLift a) rfl (γ (cls a)) (hEnd a) (hγ (cls a)).1
      have hTrace (a : Prior) : range (π ∘ p (cls a) (sub a)) = (fixed a).trace :=
        original_lift_projected_trace_eq (fixed a) (p (cls a) (sub a)) (fun _ => rfl)
          (γ (cls a)) (hpDeck (cls a) (sub a))
      have hDistinct (a : Prior) : j ≠ cls a := by
        intro h
        have hlt := a.property
        change (cls a).val < k at hlt
        rw [← h] at hlt
        exact (Nat.lt_irrefl k) hlt
      have hFixedDisj (a : Prior) (i : Fin (n j)) :
          Disjoint (fixed a).trace (range (π ∘ p j i)) := by
        rw [← hTrace a]
        exact (hPair (show (⟨j,i⟩ : (Σ l : Fin m, Fin (n l))) ≠ a.val from fun he =>
          hDistinct a (congrArg Sigma.fst he))).symm
      have hPairWithin : Pairwise (fun i i' : Fin (n j) =>
          Disjoint (range (π ∘ p j i)) (range (π ∘ p j i'))) := by
        intro i i' h
        have he : (⟨j,i⟩ : (Σ l : Fin m, Fin (n l))) ≠ ⟨j,i'⟩ := sigma_mk_injective.ne h
        have ho : Disjoint (range (π ∘ q j i)) (range (π ∘ q j i')) :=
          @hOld ⟨j,i⟩ ⟨j,i'⟩ he
        rw [hpImage,hpImage]
        exact disjoint_image_of_injective (A.map 1).injective ho
      obtain ⟨B,R,hInj,hR,hNew,hFix⟩ :=
        exists_actual_cusp_class_family_placement Δ F z hz (γ j) (hγ j) (P j) (L j) (hL j)
          (hForm j) e he heSmall (hRegion j) (p j)
          (hp j) (hpReg j) (hpSimple j) (hpDeck j) (hpInside j)
          hPairWithin fixed hNonNull (fun a => γ (cls a)) fixedLift (fun _ => rfl) hEnd
          (fun a => hClasses (hDistinct a)) hFixedDisj
      let A' := A.followedBy B
      let r' := Function.update r j R
      have hNE (l : Fin m) (hl : l.val < k) : l ≠ j := by
        intro he
        rw [he] at hl
        exact (Nat.lt_irrefl k) hl
      have hNewRange (i : Fin (n j)) : range (move A' j i) = range (rail j (R i)) := by
        have he : move A' j i = fun t => B.coverLift (1,p j i t) := by
          funext t
          exact CompactCutIsotopy.coverLift_followedBy A B 1 (q j i t)
        rw [he]
        exact hNew i
      have hOldRange (l : Fin m) (i : Fin (n l)) (hl : l.val < k) :
          range (move A' l i) = range (rail l (r l i)) := by
        let a : Prior := ⟨⟨l,i⟩,hl⟩
        have he : move A' l i = p l i := by
          funext t
          change (A.followedBy B).coverLift (1,q l i t) = p l i t
          rw [CompactCutIsotopy.coverLift_followedBy]
          have hm : π (p l i t) ∈ (fixed a).trace := hTrace a ▸ mem_range_self t
          exact hFix a 1 (p l i t) hm
        rw [he]
        exact (hPlaced l i hl).2
      refine ⟨A',r',?_,?_⟩
      · intro l hl
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | he
        · rw [show r' l = r l from Function.update_of_ne (hNE l hlt) _ _]
          exact hInject l hlt
        · have he' : l = j := Fin.ext he
          subst l
          rw [show r' j = R from Function.update_self ..]
          exact hInj
      · intro l i hl
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | he
        · have hEq : r' l = r l := Function.update_of_ne (hNE l hlt) _ _
          rw [hEq]
          exact ⟨(hPlaced l i hlt).1,hOldRange l i hlt⟩
        · have he' : l = j := Fin.ext he
          subst l
          rw [show r' j = R from Function.update_self ..]
          exact ⟨hR i,hNewRange i⟩
  obtain ⟨A,r,hInj,hPlaced⟩ := hReady m le_rfl
  exact ⟨A,r,fun j => hInj j j.isLt,fun j i => (hPlaced j i j.isLt).1,
    fun j i => (hPlaced j i j.isLt).2⟩

end WP.Spectral.RelativeGeodesic
