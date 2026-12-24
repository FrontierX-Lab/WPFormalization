import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiClassFamily

/-! Sequential placement of a finite family of the original axial classes
on their pairwise separated actual radial bands. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Place the entire finite aligned axial family in one actual motion.
Repeated contours get distinct radii within their class. Distinct classes
keep the prescribed disjoint bands throughout the successive placements.
The additional actual non-null contours remain fixed on every sheet. -/
theorem exists_actual_axial_families_placement_preserving_companions {ι : Type*} [Finite ι] {m : ℕ} (n : Fin m → ℕ)
    (γ : Fin m → Γ) (hγ : ∀ j, 2 < |Matrix.trace (γ j : SL(2, ℝ)).val|)
    (q : (j : Fin m) → Fin (n j) → ℝ → ℍ)
    (hq : ∀ j i, ContDiff ℝ ∞ (fun t => (q j i t : ℂ)))
    (hReg : ∀ j i t, deriv (fun s => (q j i s : ℂ)) t ≠ 0)
    (hSimple : ∀ j i, InjOn (π ∘ q j i) (Ico (0 : ℝ) 1))
    (hDeck : ∀ j i t, q j i (t+1) = γ j • q j i t)
    (hInside : ∀ j i t, π (q j i t) ∈ interior (imageDomain Γ C))
    (hOld : Pairwise (fun a b : (Σ j : Fin m, Fin (n j)) =>
      Disjoint (range (π ∘ q a.1 a.2)) (range (π ∘ q b.1 b.2))))
    (hClasses : Pairwise (fun j l => ∀ a : Γ,
      ((a⁻¹ * γ l * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ j : SL(2, ℝ))))
    (companion : ι → ClosedLoop (OrbitSurface Γ)) (hPNonNull : ∀ a, basedClass (companion a) ≠ 1)
    (δP : ι → Γ) (LP : ι → C(unitInterval, ℍ)) (hPLift : ∀ a, π ∘ LP a = (companion a).map)
    (hPEnd : ∀ a, LP a 1 = (δP a : SL(2, ℝ)) • LP a 0)
    (hPExclude : ∀ j a (b : Γ),
      ((b⁻¹ * δP a * b : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ j : SL(2, ℝ)))
    (hPOld : ∀ a j i, Disjoint (companion a).trace (range (π ∘ q j i)))
    (ρ lo hi R₀ : Fin m → ℝ) (hLo : ∀ j, -(ρ j) < lo j) (hHi : ∀ j, hi j < ρ j)
    (hR₀ : ∀ j, R₀ j ∈ Ioo (lo j) (hi j))
    (hρ : ∀ j, ρ j ≤ Real.arsinh (1 / Real.sinh (translationLength (γ j : SL(2, ℝ)) / 2))) :
    let P (j : Fin m) := conjugator (γ j) (hγ j)
    let Rail (j : Fin m) (r : ℝ) := range (fun s : ℝ => π (P j • fermiPoint r s))
    (∀ j r, r ∈ Ioo (lo j) (hi j) → Rail j r ⊆ interior (imageDomain Γ C)) →
    (Pairwise fun j l => ∀ r ∈ Ioo (lo j) (hi j), ∀ s ∈ Ioo (lo l) (hi l),
      Disjoint (Rail j r) (Rail l s)) →
    (∀ a j r, r ∈ Ioo (lo j) (hi j) → Disjoint (Rail j r) (companion a).trace) →
    ∃ (A : CompactCutIsotopy Γ C) (r : (j : Fin m) → Fin (n j) → ℝ),
      (∀ j, Injective (r j)) ∧ (∀ j i, r j i ∈ Ioo (lo j) (hi j)) ∧
      (∀ j i, range (fun t : ℝ => A.coverLift (1,q j i t)) =
        range (fun s : ℝ => P j • fermiPoint (r j i) s)) ∧
      ∀ a (t : unitInterval) x, π x ∈ (companion a).trace → A.coverLift (t,x) = x := by
  classical
  let P (j : Fin m) := conjugator (γ j) (hγ j)
  let rail (j : Fin m) (r : ℝ) (s : ℝ) := P j • fermiPoint r s
  let Rail (j : Fin m) (r : ℝ) := range (π ∘ rail j r)
  let Allowed (j : Fin m) := Ioo (lo j) (hi j)
  let move (A : CompactCutIsotopy Γ C) (j : Fin m) (i : Fin (n j)) (t : ℝ) := A.coverLift (1,q j i t)
  dsimp only
  intro hRailIn hRailDis hPRail
  let Stable (A : CompactCutIsotopy Γ C) :=
    ∀ a (t : unitInterval) x, π x ∈ (companion a).trace → A.coverLift (t,x) = x
  let Ready (k : ℕ) (A : CompactCutIsotopy Γ C) (r : (j : Fin m) → Fin (n j) → ℝ) :=
    (∀ j : Fin m, j.val < k → Injective (r j)) ∧
      (∀ (j : Fin m) (i : Fin (n j)), j.val < k →
        r j i ∈ Allowed j ∧ range (move A j i) = range (rail j (r j i))) ∧ Stable A
  have hReady : ∀ k : ℕ, k ≤ m → ∃ (A : CompactCutIsotopy Γ C)
      (r : (j : Fin m) → Fin (n j) → ℝ), Ready k A r := by
    intro k
    induction k with
    | zero =>
      intro _
      let A : CompactCutIsotopy Γ C := CompactCutIsotopy.identity
      exact ⟨A,(fun j _ => R₀ j),fun j hj => (Nat.not_lt_zero j.val hj).elim,
        fun j _ hj => (Nat.not_lt_zero j.val hj).elim,
        fun _ t x _ => A.coverLift_eq_self_of_projected_fixed x (fun _ => rfl) t⟩
    | succ k ih =>
      intro hkm
      obtain ⟨A,r,hInject,hPlaced,hStable⟩ := ih (Nat.le_of_succ_le hkm)
      let j : Fin m := ⟨k,Nat.lt_of_succ_le hkm⟩
      let p := move A
      have hpData (l : Fin m) (i : Fin (n l)) := A.regular_endpoint_coverLift (q l i) (hq l i) (hReg l i)
      have hp (l : Fin m) (i : Fin (n l)) : ContDiff ℝ ∞ (fun t => (p l i t : ℂ)) := (hpData l i).1
      have hpReg (l : Fin m) (i : Fin (n l)) : ∀ t, deriv (fun s => (p l i s : ℂ)) t ≠ 0 := (hpData l i).2.1
      have hpSimple (l : Fin m) (i : Fin (n l)) : InjOn (π ∘ p l i) (Ico (0 : ℝ) 1) :=
        (hpData l i).2.2 _ (hSimple l i)
      have hpDeck (l : Fin m) (i : Fin (n l)) (t : ℝ) : p l i (t+1) = γ l • p l i t := by
        change A.coverLift (1,q l i (t+1)) = _
        rw [hDeck,A.coverLift_smul]
      have hpProj (l : Fin m) (i : Fin (n l)) (t : ℝ) :
          π (p l i t) = A.map 1 (π (q l i t)) := A.coverLift_projected 1 (q l i t)
      have hpInside (l : Fin m) (i : Fin (n l)) (t : ℝ) :
          π (p l i t) ∈ interior (imageDomain Γ C) := by
        rw [hpProj]
        exact A.mapsTo_actual_cut_interior 1 (hInside l i t)
      have hpImage (l : Fin m) (i : Fin (n l)) : range (π ∘ p l i) = A.map 1 '' range (π ∘ q l i) := by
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
      let L (a : Prior) : C(unitInterval, ℍ) :=
        ⟨fun t => p (cls a) (sub a) t.val,(hCont a).comp continuous_subtype_val⟩
      have hEnd (a : Prior) : L a 1 = (γ (cls a) : SL(2, ℝ)) • L a 0 := by
        change p (cls a) (sub a) 1 = γ (cls a) • p (cls a) (sub a) 0
        simpa only [zero_add] using hpDeck (cls a) (sub a) 0
      have hΓNe (l : Fin m) : γ l ≠ 1 := by
        intro h
        have he := hγ l
        rw [h] at he
        norm_num [Matrix.trace_fin_two] at he
      have hNonNull (a : Prior) : basedClass (fixed a) ≠ 1 :=
        WP.V5.Local.ConformalWitness.AnnulusTail.nonidentity_endpoint_basedClass_ne_one
          Γ (fixed a) (L a) rfl (γ (cls a)) (hEnd a) (hΓNe (cls a))
      have hTrace (a : Prior) : range (π ∘ p (cls a) (sub a)) = (fixed a).trace :=
        original_lift_projected_trace_eq (fixed a) (p (cls a) (sub a)) (fun _ => rfl)
          (γ (cls a)) (hpDeck (cls a) (sub a))
      have hDistinct (a : Prior) : j ≠ cls a := by
        intro h
        have hlt := a.property
        change (cls a).val < k at hlt
        rw [← h] at hlt
        exact (Nat.lt_irrefl k) hlt
      have hPrev (a : Prior) : (fixed a).trace = Rail (cls a) (r (cls a) (sub a)) := by
        rw [← hTrace a,range_comp,(hPlaced (cls a) (sub a) a.property).2]
        exact (range_comp π (rail (cls a) (r (cls a) (sub a)))).symm
      have hFixedDisj (a : Prior) (i : Fin (n j)) :
          Disjoint (fixed a).trace (range (π ∘ p j i)) := by
        rw [← hTrace a]
        exact (hPair (show (⟨j,i⟩ : (Σ l : Fin m, Fin (n l))) ≠ a.val from fun he =>
          hDistinct a (congrArg Sigma.fst he))).symm
      let allFixed : Prior ⊕ ι → ClosedLoop (OrbitSurface Γ) := Sum.elim fixed companion
      let allDeck : Prior ⊕ ι → Γ := Sum.elim (fun a => γ (cls a)) δP
      let allLift : Prior ⊕ ι → C(unitInterval, ℍ) := Sum.elim L LP
      have hAllNonNull (a : Prior ⊕ ι) : basedClass (allFixed a) ≠ 1 := by
        cases a with
        | inl a => exact hNonNull a
        | inr a => exact hPNonNull a
      have hAllLift (a : Prior ⊕ ι) : π ∘ allLift a = (allFixed a).map := by
        cases a with
        | inl a => rfl
        | inr a => exact hPLift a
      have hAllEnd (a : Prior ⊕ ι) : allLift a 1 = (allDeck a : SL(2, ℝ)) • allLift a 0 := by
        cases a with
        | inl a => exact hEnd a
        | inr a => exact hPEnd a
      have hAllExclude (a : Prior ⊕ ι) (b : Γ) :
          ((b⁻¹ * allDeck a * b : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ j : SL(2, ℝ)) := by
        cases a with
        | inl a => exact hClasses (hDistinct a) b
        | inr a => exact hPExclude j a b
      have hAllOld (a : Prior ⊕ ι) (i : Fin (n j)) :
          Disjoint (allFixed a).trace (range (π ∘ p j i)) := by
        cases a with
        | inl a => exact hFixedDisj a i
        | inr a =>
          rw [hpImage]
          apply disjoint_left.mpr
          rintro x hx ⟨y,hy,hyx⟩
          change x ∈ (companion a).trace at hx
          obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
          have hA : A.map 1 (π z) = π z := (A.coverLift_projected 1 z).symm.trans
            (congrArg π (hStable a 1 z hx))
          have he : y = π z := (A.map 1).injective (hyx.trans hA.symm)
          exact disjoint_left.mp (hPOld a j i) hx (he ▸ hy)
      have hSafe (R : ℝ) (hR : R ∈ Allowed j) (s : ℝ) :
          π (P j • fermiPoint R s) ∈ interior (imageDomain Γ C) \ ⋃ a, (allFixed a).trace := by
        have hs : π (P j • fermiPoint R s) ∈ Rail j R := mem_range_self s
        refine ⟨hRailIn j R hR hs,?_⟩
        intro h
        obtain ⟨a,ha⟩ := mem_iUnion.mp h
        cases a with
        | inl a =>
          change π (P j • fermiPoint R s) ∈ (fixed a).trace at ha
          rw [hPrev a] at ha
          exact disjoint_left.mp (hRailDis (hDistinct a) R hR (r (cls a) (sub a))
            (hPlaced (cls a) (sub a) a.property).1) hs ha
        | inr a => exact disjoint_left.mp (hPRail a j R hR) hs ha
      have hPairWithin : Pairwise (fun i i' : Fin (n j) =>
          Disjoint (range (π ∘ p j i)) (range (π ∘ p j i'))) := by
        intro i i' h
        have he : (⟨j,i⟩ : (Σ l : Fin m, Fin (n l))) ≠ ⟨j,i'⟩ := sigma_mk_injective.ne h
        have ho : Disjoint (range (π ∘ q j i)) (range (π ∘ q j i')) :=
          @hOld ⟨j,i⟩ ⟨j,i'⟩ he
        rw [hpImage,hpImage]
        exact disjoint_image_of_injective (A.map 1).injective ho
      obtain ⟨B,R,hInj,hR,hNew,hFix⟩ :=
        exists_actual_fermi_class_family_placement Δ F z hz (γ j) (hγ j) (p j)
          (hp j) (hpReg j) (hpSimple j) (hpDeck j) (hpInside j)
          hPairWithin allFixed hAllNonNull allDeck allLift hAllLift hAllEnd hAllExclude hAllOld
          (ρ j) (lo j) (hi j) (R₀ j) (hLo j) (hHi j) (hR₀ j) (hρ j) hSafe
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
          exact hFix (Sum.inl a) 1 (p l i t) hm
        rw [he]
        exact (hPlaced l i hl).2
      refine ⟨A',r',?_,?_,?_⟩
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
      · intro a t x hx
        change (A.followedBy B).coverLift (t,x) = x
        rw [A.coverLift_followedBy,hStable a t x hx,hFix (Sum.inr a) t x hx]
  obtain ⟨A,r,hInj,hPlaced,hStable⟩ := hReady m le_rfl
  exact ⟨A,r,fun j => hInj j j.isLt,fun j i => (hPlaced j i j.isLt).1,
    fun j i => (hPlaced j i j.isLt).2,hStable⟩

include hz in
/-- Place the entire finite aligned axial family in one actual motion.
Repeated contours get distinct radii within their class. Distinct classes
keep the prescribed disjoint bands throughout the successive placements. -/
theorem exists_actual_axial_families_placement {m : ℕ} (n : Fin m → ℕ)
    (γ : Fin m → Γ) (hγ : ∀ j, 2 < |Matrix.trace (γ j : SL(2, ℝ)).val|)
    (q : (j : Fin m) → Fin (n j) → ℝ → ℍ)
    (hq : ∀ j i, ContDiff ℝ ∞ (fun t => (q j i t : ℂ)))
    (hReg : ∀ j i t, deriv (fun s => (q j i s : ℂ)) t ≠ 0)
    (hSimple : ∀ j i, InjOn (π ∘ q j i) (Ico (0 : ℝ) 1))
    (hDeck : ∀ j i t, q j i (t+1) = γ j • q j i t)
    (hInside : ∀ j i t, π (q j i t) ∈ interior (imageDomain Γ C))
    (hOld : Pairwise (fun a b : (Σ j : Fin m, Fin (n j)) =>
      Disjoint (range (π ∘ q a.1 a.2)) (range (π ∘ q b.1 b.2))))
    (hClasses : Pairwise (fun j l => ∀ a : Γ,
      ((a⁻¹ * γ l * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ j : SL(2, ℝ))))
    (ρ lo hi R₀ : Fin m → ℝ) (hLo : ∀ j, -(ρ j) < lo j) (hHi : ∀ j, hi j < ρ j)
    (hR₀ : ∀ j, R₀ j ∈ Ioo (lo j) (hi j))
    (hρ : ∀ j, ρ j ≤ Real.arsinh (1 / Real.sinh (translationLength (γ j : SL(2, ℝ)) / 2))) :
    let P (j : Fin m) := conjugator (γ j) (hγ j)
    let Rail (j : Fin m) (r : ℝ) := range (fun s : ℝ => π (P j • fermiPoint r s))
    (∀ j r, r ∈ Ioo (lo j) (hi j) → Rail j r ⊆ interior (imageDomain Γ C)) →
    (Pairwise fun j l => ∀ r ∈ Ioo (lo j) (hi j), ∀ s ∈ Ioo (lo l) (hi l),
      Disjoint (Rail j r) (Rail l s)) →
    ∃ (A : CompactCutIsotopy Γ C) (r : (j : Fin m) → Fin (n j) → ℝ),
      (∀ j, Injective (r j)) ∧ (∀ j i, r j i ∈ Ioo (lo j) (hi j)) ∧
      ∀ j i, range (fun t : ℝ => A.coverLift (1,q j i t)) =
        range (fun s : ℝ => P j • fermiPoint (r j i) s) := by
  dsimp only
  intro hRailIn hRailDis
  obtain ⟨A,r,hInj,hR,hPlaced,_⟩ := exists_actual_axial_families_placement_preserving_companions Δ F z hz
    n γ hγ q hq hReg hSimple hDeck hInside hOld hClasses (ι := Empty)
    (fun a => a.elim) (fun a => a.elim) (fun a => a.elim) (fun a => a.elim)
    (fun a => a.elim) (fun a => a.elim) (fun _ a => a.elim) (fun a => a.elim)
    ρ lo hi R₀ hLo hHi hR₀ hρ hRailIn hRailDis (fun a => a.elim)
  exact ⟨A,r,hInj,hR,hPlaced⟩

end WP.Spectral.RelativeGeodesic
