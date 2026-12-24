import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualNextFermiParallel
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAmbientFreeFermiPlacement

/-! Actual finite placement of one primitive Fermi class, including all
repeated original interfaces and their exact original lifts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Function Set Topology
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
/-- All original contours with the same aligned primitive deck are
placed on distinct actual rails of the prescribed protected open band.
The whole starting family is transported by a single compact cut
isotopy, which fixes the given contours of different classes. -/
theorem exists_actual_fermi_class_family_placement {ι : Type*} [Finite ι] {n : ℕ}
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (q : Fin n → ℝ → ℍ)
    (hq : ∀ i, ContDiff ℝ ∞ (fun t => (q i t : ℂ)))
    (hReg : ∀ i t, deriv (fun s => (q i s : ℂ)) t ≠ 0)
    (hSimple : ∀ i, InjOn (π ∘ q i) (Ico (0 : ℝ) 1))
    (hDeck : ∀ i t, q i (t+1) = γ • q i t)
    (hInterior : ∀ i t, π (q i t) ∈ interior (imageDomain Γ C))
    (hPair : Pairwise (fun i j => Disjoint (range (π ∘ q i)) (range (π ∘ q j))))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (Lδ : ι → C(unitInterval, ℍ))
    (hLiftδ : ∀ i, π ∘ Lδ i = (fixed i).map)
    (hEndδ : ∀ i, Lδ i 1 = (δ i : SL(2, ℝ)) • Lδ i 0)
    (hExclude : ∀ i (c : Γ), ((c⁻¹ * δ i * c : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ)))
    (hFixedOld : ∀ j i, Disjoint (fixed j).trace (range (π ∘ q i)))
    (ρ lo hi R₀ : ℝ) (hLo : -ρ < lo) (hHi : hi < ρ) (hR₀ : R₀ ∈ Ioo lo hi)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))) :
    let P := conjugator γ hγ
    (∀ r ∈ Ioo lo hi, ∀ s : ℝ, π (P • fermiPoint r s) ∈
      interior (imageDomain Γ C) \ ⋃ i, (fixed i).trace) →
    ∃ (A : CompactCutIsotopy Γ C) (r : Fin n → ℝ),
      Injective r ∧ (∀ i, r i ∈ Ioo lo hi) ∧
      (∀ i, range (fun t : ℝ => A.coverLift (1,q i t)) =
        range (fun s : ℝ => P • fermiPoint (r i) s)) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → A.coverLift (t,x) = x := by
  classical
  let P := conjugator γ hγ
  let rail (r : ℝ) (s : ℝ) := P • fermiPoint r s
  let Rail (r : ℝ) := range (π ∘ rail r)
  let Allowed := Ioo lo hi
  let move (A : CompactCutIsotopy Γ C) (i : Fin n) (t : ℝ) := A.coverLift (1,q i t)
  dsimp only
  intro hBand
  have hTube (r : ℝ) (hr : r ∈ Allowed) : |r| < ρ := abs_lt.mpr ⟨hLo.trans hr.1,hr.2.trans hHi⟩
  have hRailIn (r : ℝ) (hr : r ∈ Allowed) : Rail r ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨s,rfl⟩
    exact (hBand r hr s).1
  have hRailDiff (j : ι) (r : ℝ) (hr : r ∈ Allowed) : Disjoint (fixed j).trace (Rail r) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨s,rfl⟩
    exact (hBand r hr s).2 (mem_iUnion.mpr ⟨j,hx⟩)
  let Stable (A : CompactCutIsotopy Γ C) :=
    ∀ j (t : unitInterval) x, π x ∈ (fixed j).trace → A.coverLift (t,x) = x
  let Ready (k : ℕ) (A : CompactCutIsotopy Γ C) (r : Fin n → ℝ) :=
    (∀ i j : Fin n, i.val < k → j.val < k → r i = r j → i = j) ∧
      (∀ i : Fin n, i.val < k → r i ∈ Allowed ∧ range (move A i) = range (rail (r i))) ∧ Stable A
  have hReady : ∀ k : ℕ, k ≤ n → ∃ (A : CompactCutIsotopy Γ C) (r : Fin n → ℝ), Ready k A r := by
    intro k
    induction k with
    | zero =>
      intro _
      let A : CompactCutIsotopy Γ C := CompactCutIsotopy.identity
      exact ⟨A,fun _ => R₀,fun i _ hi => (Nat.not_lt_zero i.val hi).elim,
        fun i hi => (Nat.not_lt_zero i.val hi).elim,
        fun j t x hx => A.coverLift_eq_self_of_projected_fixed x (fun _ => rfl) t⟩
    | succ k ih =>
      intro hkn
      obtain ⟨A,r,hInject,hPlaced,hStable⟩ := ih (Nat.le_of_succ_le hkn)
      let i : Fin n := ⟨k,Nat.lt_of_succ_le hkn⟩
      let p := move A
      have hpData (j : Fin n) := A.regular_endpoint_coverLift (q j) (hq j) (hReg j)
      have hp : ∀ j, ContDiff ℝ ∞ (fun t => (p j t : ℂ)) := fun j => (hpData j).1
      have hpReg : ∀ j t, deriv (fun s => (p j s : ℂ)) t ≠ 0 := fun j => (hpData j).2.1
      have hpSimple (j : Fin n) : InjOn (π ∘ p j) (Ico (0 : ℝ) 1) := (hpData j).2.2 _ (hSimple j)
      have hpDeck (j : Fin n) (t : ℝ) : p j (t+1) = γ • p j t := by
        change A.coverLift (1,q j (t+1)) = _
        rw [hDeck,A.coverLift_smul]
      have hpProj (j : Fin n) (t : ℝ) : π (p j t) = A.map 1 (π (q j t)) :=
        A.coverLift_projected 1 (q j t)
      have hpInside (j : Fin n) (t : ℝ) : π (p j t) ∈ interior (imageDomain Γ C) := by
        rw [hpProj]
        exact A.mapsTo_actual_cut_interior 1 (hInterior j t)
      have hpImage (j : Fin n) : range (π ∘ p j) = A.map 1 '' range (π ∘ q j) := by
        rw [← range_comp]
        congr 1
        funext t
        exact hpProj j t
      have hPairP : Pairwise (fun j l => Disjoint (range (π ∘ p j)) (range (π ∘ p l))) := by
        intro j l hjl
        rw [hpImage,hpImage]
        exact disjoint_image_of_injective (A.map 1).injective (hPair hjl)
      have hpFixed (s : ι) (j : Fin n) : Disjoint (fixed s).trace (range (π ∘ p j)) := by
        apply disjoint_left.mpr
        rintro y hy ⟨t,ht⟩
        obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective Γ y
        have hy' : π x ∈ (fixed s).trace := hx.symm ▸ hy
        have he := A.coverLift_projected 1 x
        rw [hStable s 1 x hy',hx] at he
        have hpEq : A.map 1 (π (q j t)) = y := (hpProj j t).symm.trans ht
        have hxEq := (A.map 1).injective (hpEq.trans he)
        exact disjoint_left.mp (hFixedOld s j) hy ⟨t,hxEq⟩
      have hPrevRail (j : Fin n) (hj : j.val < k) : range (π ∘ p j) = Rail (r j) := by
        rw [range_comp,(hPlaced j hj).2]
        exact (range_comp π (rail (r j))).symm
      have hStep : ∃ (D : CompactCutIsotopy Γ C) (R : ℝ) (w : ℝ → ℍ),
          R ∈ Allowed ∧ (∀ j : Fin n, j.val < k → R ≠ r j) ∧
          (∀ t, w t = D.coverLift (1,p i t)) ∧ range w = range (rail R) ∧
          Stable D ∧
          ∀ j : Fin n, j.val < k → ∀ (t : unitInterval) x, π x ∈ range (π ∘ p j) → D.coverLift (t,x) = x := by
        by_cases hk : k = 0
        · obtain ⟨D,w,hMove,_,_,_,_,hRange,hFix⟩ :=
            exists_actual_free_matrix_fermi_parallel_placement_in_protected_band Δ F z hz γ hγ (p i) (hp i)
              (hpReg i) (hpSimple i) (hpDeck i) (hpInside i) fixed hNonNull δ Lδ hLiftδ hEndδ hExclude ρ lo hi R₀
              hLo hHi hR₀ hρ (fun j => hpFixed j i) hBand
          exact ⟨D,R₀,w,hR₀,fun j hj => (Nat.not_lt_zero j.val (hk ▸ hj)).elim,
            hMove,hRange,hFix,fun j hj => (Nat.not_lt_zero j.val (hk ▸ hj)).elim⟩
        · let J := {j : Fin n // j.val < k}
          let B := (Finset.univ : Finset J).image (fun j => r j.val)
          have hB : B.Nonempty := by
            let j : J := ⟨⟨0,by omega⟩,Nat.pos_of_ne_zero hk⟩
            exact ⟨r j.val,Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩
          have hBE (R : ℝ) (hR : R ∈ B) : ∃ j : J, r j.val = R := by
            obtain ⟨j,_,he⟩ := Finset.mem_image.mp hR
            exact ⟨j,he⟩
          have hBAllowed : (B : Set ℝ) ⊆ Allowed := fun R hR => by
            obtain ⟨j,rfl⟩ := hBE R hR
            exact (hPlaced j.val j.property).1
          have hContP (j : J) : Continuous (p j.val) :=
            UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (hp j.val).continuous
          let fp (j : J) := closedLoop_of_periodic_lift (p j.val) (hContP j) γ (hpDeck j.val)
          let Lp (j : J) : C(unitInterval, ℍ) := ⟨fun t => p j.val t.val,
            (hContP j).comp continuous_subtype_val⟩
          have hLpEnd (j : J) : Lp j 1 = (γ : SL(2, ℝ)) • Lp j 0 := by
            change p j.val 1 = γ • p j.val 0
            simpa only [zero_add] using hpDeck j.val 0
          have hTraceP (j : J) : range (π ∘ p j.val) = (fp j).trace :=
            original_lift_projected_trace_eq (fp j) (p j.val) (fun _ => rfl) γ (hpDeck j.val)
          have hΓNe : γ ≠ 1 := by
            intro he
            rw [he] at hγ
            norm_num [Matrix.trace_fin_two] at hγ
          let fixed' : ι ⊕ J → ClosedLoop (OrbitSurface Γ) := Sum.elim fixed fp
          let δ' : ι ⊕ J → Γ := Sum.elim δ (fun _ => γ)
          let L' : ι ⊕ J → C(unitInterval, ℍ) := Sum.elim Lδ Lp
          have hNonNull' (j : ι ⊕ J) : basedClass (fixed' j) ≠ 1 := by
            cases j with
            | inl j => exact hNonNull j
            | inr j =>
              exact WP.V5.Local.ConformalWitness.AnnulusTail.nonidentity_endpoint_basedClass_ne_one
                Γ (fp j) (Lp j) rfl γ (hLpEnd j) hΓNe
          have hL' (j : ι ⊕ J) : π ∘ L' j = (fixed' j).map := by
            cases j with
            | inl j => exact hLiftδ j
            | inr j => rfl
          have hEnd' (j : ι ⊕ J) : L' j 1 = (δ' j : SL(2, ℝ)) • L' j 0 := by
            cases j with
            | inl j => exact hEndδ j
            | inr j => exact hLpEnd j
          have hNoIJ (j : J) : i ≠ j.val := by
            intro he
            have hlt := j.property
            rw [← he] at hlt
            exact (Nat.lt_irrefl k) hlt
          obtain ⟨R,D,w,hR,hRT,hFresh,hMove,_,_,_,_,hRange,hFix⟩ :=
            exists_actual_next_fermi_parallel_in_allowed_gap Δ F z hz γ hγ (p i) (hp i) (hpReg i)
              (hpSimple i) (hpDeck i) (hpInside i) fixed' hNonNull' δ' L' hL' hEnd' ρ hρ B hB Allowed
              isOpen_Ioo hBAllowed (by
                intro j
                cases j with
                | inl j => exact hpFixed j i
                | inr j =>
                  change Disjoint (fp j).trace (range (π ∘ p i))
                  rw [← hTraceP j]
                  exact (hPairP (hNoIJ j)).symm)
              (by
                intro s hs
                obtain ⟨j,rfl⟩ := hBE s hs
                have hj := (hPlaced j.val j.property).1
                refine ⟨hTube _ hj,hRailIn _ hj,?_⟩
                change Disjoint (range (π ∘ p i)) (Rail (r j.val))
                rw [← hPrevRail j.val j.property]
                exact hPairP (hNoIJ j))
              (by
                intro j hDiff r hr
                cases j with
                | inl j => exact hRailDiff j r (hBAllowed hr)
                | inr j =>
                  have he := hDiff (1 : Γ)
                  change ((((1 : Γ)⁻¹ * γ * 1 : Γ) : SL(2, ℝ))) ∉ Subgroup.zpowers (γ : SL(2, ℝ)) at he
                  rw [inv_one,one_mul,mul_one] at he
                  exact (he (Subgroup.mem_zpowers (γ : SL(2, ℝ)))).elim)
              (by
                intro j
                cases j with
                | inl j => exact Or.inl (hExclude j)
                | inr j =>
                  refine Or.inr ⟨r j.val,Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩,Or.inl rfl,?_⟩
                  intro t
                  have hMem : p j.val t.val ∈ range (rail (r j.val)) :=
                    (hPlaced j.val j.property).2 ▸ mem_range_self t.val
                  obtain ⟨s,hs⟩ := hMem
                  change (originalFermiSecantChart P (p j.val t.val)).im = r j.val
                  rw [← hs]
                  exact congrArg Complex.im (originalFermiSecantChart_point P (r j.val) s))
          refine ⟨D,R,w,hR,?_,hMove,hRange,fun j => hFix (Sum.inl j),?_⟩
          · intro j hj he
            exact hFresh (he.symm ▸ Finset.mem_image.mpr
              ⟨(⟨j,hj⟩ : J),Finset.mem_univ (⟨j,hj⟩ : J),rfl⟩)
          · intro j hj t x hx
            exact hFix (Sum.inr ⟨j,hj⟩) t x (hTraceP ⟨j,hj⟩ ▸ hx)
      obtain ⟨D,R,w,hR,hFresh,hW,hRange,hFix,hPrior⟩ := hStep
      let A' := A.followedBy D
      let r' : Fin n → ℝ := Function.update r i R
      have hOld (j : Fin n) (hj : j.val < k) : move A' j = p j := by
        funext t
        change (A.followedBy D).coverLift (1,q j t) = p j t
        rw [CompactCutIsotopy.coverLift_followedBy]
        exact hPrior j hj 1 (p j t) (mem_range_self t)
      have hNew : move A' i = w := by
        funext t
        change (A.followedBy D).coverLift (1,q i t) = w t
        rw [CompactCutIsotopy.coverLift_followedBy]
        exact (hW t).symm
      have hNE (j : Fin n) (hj : j.val < k) : j ≠ i := by
        intro he
        rw [he] at hj
        exact (Nat.lt_irrefl k) hj
      refine ⟨A',r',?_,?_,?_⟩
      · intro j l hj hl he
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hl' | hl'
          · apply hInject j l hj' hl'
            simpa only [r',Function.update_of_ne (hNE j hj'),Function.update_of_ne (hNE l hl')] using he
          · have hlEq : l = i := Fin.ext hl'
            subst l
            rw [show r' j = r j from Function.update_of_ne (hNE j hj') _ _,show r' i = R from Function.update_self ..] at he
            exact False.elim (hFresh j hj' he.symm)
        · have hjEq : j = i := Fin.ext hj'
          subst j
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hl' | hl'
          · rw [show r' i = R from Function.update_self ..,show r' l = r l from Function.update_of_ne (hNE l hl') _ _] at he
            exact False.elim (hFresh l hl' he)
          · exact (Fin.ext hl').symm
      · intro j hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
        · rw [hOld j hj',show r' j = r j from Function.update_of_ne (hNE j hj') _ _]
          exact hPlaced j hj'
        · have hjEq : j = i := Fin.ext hj'
          subst j
          rw [hNew,show r' i = R from Function.update_self ..]
          exact ⟨hR,hRange⟩
      · intro j t x hx
        change (A.followedBy D).coverLift (t,x) = x
        rw [CompactCutIsotopy.coverLift_followedBy,hStable j t x hx,hFix j t x hx]
  obtain ⟨A,r,hInject,hPlaced,hStable⟩ := hReady n le_rfl
  exact ⟨A,r,fun _ _ => hInject _ _ (Fin.isLt _) (Fin.isLt _),
    fun i => (hPlaced i i.isLt).1,fun i => (hPlaced i i.isLt).2,hStable⟩

end WP.Spectral.RelativeGeodesic
