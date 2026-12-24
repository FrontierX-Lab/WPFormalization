import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialItineraryCorners
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeLiftedLogLambda
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapePhysicalLengthJets

/-! The entire physical cuff period contracts the original quotient-tile
log-lambda jets by the derivative of its literal marked physical length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set Metric
open scoped Topology UpperHalfPlane MatrixGroups BigOperators
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC.FiniteForestGeometry

private theorem shape_contact_reindex_derivatives {v w v' w' : Fin 3 → ℝ} {ε : ℝ}
    (J : ActualOriginContactCuspJets v w ε) (hv : v = v') (hw : w = w') :
    ∃ K : ActualOriginContactCuspJets v' w' ε,
      K.rotation = J.rotation ∧ K.row = J.row ∧ K.pole = J.pole := by
  subst v'
  subst w'
  exact ⟨J,rfl,rfl,rfl⟩

private theorem shape_contact_entry_zero {v w : Fin 3 → ℝ} {ε : ℝ}
    (J : ActualOriginContactCuspJets v w ε) :
    J.entryCorners 0 + J.rotation = (if 0 < J.pole 1 then 0 else 1) + J.rotation := by
  unfold ActualOriginContactCuspJets.entryCorners
  split <;> rfl

private theorem shape_contact_entry_one {v w : Fin 3 → ℝ} {ε : ℝ}
    (J : ActualOriginContactCuspJets v w ε) :
    J.entryCorners 1 + J.rotation = (if 0 < J.pole 1 then 0 else 1) + J.rotation + 1 := by
  unfold ActualOriginContactCuspJets.entryCorners
  split
  · change 1 + J.rotation = (0 + J.rotation) + 1
    rw [zero_add,add_comm]
  · change 2 + J.rotation = (1 + J.rotation) + 1
    rw [add_right_comm]
    rfl

private theorem shape_contact_exit_zero (k : Fin 3) :
    ActualOriginContactCuspJets.exitCorners 0 + k = (2+k)+1 := by
  change 0+k = (2+k)+1
  rw [add_right_comm 2 k 1]
  rfl

private theorem shape_row_axial_pole_transport {s : Shape} {x : Coordinates s}
    (R : FiniteRealization ⟨s, x⟩) (j : Fin (s.numLeaves + 2)) (d : FreeGroup (LeafIndex s))
    (V : SL(2, ℝ)) :
    let M := actualFiniteShapeUnitCuspAxialRow R j d V
    let A := actualFiniteShapeUnitCuspAxialRow R j d 1
    actualOriginCuspRowPosition M ≠ 0 →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ V)
      (finiteKleinIdeal (actualOriginCuspRowPosition M)) = originKleinPole A := by
  intro M A hM
  have hLower : M 1 0 ≠ 0 := by
    intro he
    apply hM
    change -(M 1 1 / M 1 0) = 0
    rw [he,div_zero,neg_zero]
  have hRow : M = A*V := by simp only [M,A,actualFiniteShapeUnitCuspAxialRow,mul_one]
  have hBack : originKleinPole M =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ V⁻¹) (originKleinPole A) := by
    rw [hRow]
    simpa only [inv_inv] using originKleinPole_precompose V⁻¹ A
  have he : originKleinPole M = finiteKleinIdeal (actualOriginCuspRowPosition M) :=
    originPole_eq_finiteKleinIdeal M hLower
  rw [←he,hBack,map_inv]
  have hu : originKleinPole A ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,originKleinPole_norm]
  simpa only [inv_inv] using kleinAction_inv_closedDisk
    (Matrix.SpecialLinearGroup.mapGL ℝ V)⁻¹ hu

variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (i : Fin (s.numLeaves + 2))

local notation "S" => R.val.cusps
local notation "Γ" => R.val.cusps.lift.group
local notation "Δ" => actualGroup R.val.geometry.atlas R.val.geometry.holonomy
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Contact[" a "]" => ActualOriginAxialBaseWallContacts S i a
local notation "Exit" => ActualOriginContactCuspJets.exitCorners

set_option maxHeartbeats 3800000 in
-- The entire period shares its dependent actual chart, word basis, cusp labels and cuff frame.
/-- The complete actual physical contact sum pairs the original cell
log-lambda differential with the signed crossing vector by the exact
length derivative. All per-contact cusp jets and ordered seam conditions
are constructed from the literal finite physical period. -/
theorem actual_finite_shape_complete_cuff_pairing
    (hf : let _ := R.val.cusps.discrete
          let _ := R.val.cusps.free
          WP.Geometry.HyperbolicModel.OrbitSurface.area Γ univ ≠ ⊤)
    (a : PSLAxis Δ) [Fintype Cell] [DecidableEq Cell] [Fintype Contact[a]]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hγWord : R.val.cusps.lift.equivalence γ = a.deck)
    (Y : ℝ → {y : Coordinates s // StrictAdmissible 0 s y})
    (T : ∀ t, ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩)
    (z : ℝ → Coordinates s) (hz : ContDiffAt ℝ 1 z 0)
    (hBase : z 0 = bcFiniteForestLogLambdaRatios s x)
    (hZ : ∀ᶠ t in 𝓝 0, z t = bcFiniteForestLogLambdaRatios s (Y t).val) (ε : ℝ) :
    let c := (actualFiniteShapeWordEquiv x R.val).symm (R.val.cusps.lift.equivalence γ)
    ∃ (j₀ : Cell → Fin 3 → Fin (s.numLeaves + 2))
      (d₀ : Cell → Fin 3 → FreeGroup (LeafIndex s))
      (εrate : Contact[a] → Fin 3 → ℝ) (dl : ℝ)
      (N : ℕ) (e : Fin (N + 1) ≃ Contact[a])
      (t : Fin (N + 1) → ActualOriginLiftedFanCell S i)
      (rotation : Fin (N + 1) → Fin 3) (P : Fin (N + 1) → Fin 3 → ℝ),
      (∀ j, (e j).val = ((t j).1, CutTree.orderedLiftedWall Δ (fun _ : Fin 1 => a) 0
        (R.val.cusps.lift.equivalence (t j).2⁻¹))) ∧
      (∀ j k, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (conjugator (γ : SL(2, ℝ)) hγ))
        (finiteKleinIdeal (P j k)) = actualOriginLiftedFanVertex S i (t j) (k + rotation j)) ∧
      (∀ j k, εrate (e j) (k + rotation j) = actualOriginCoorientedCrossingRate ε
        (P j k) (P j (k+1))) ∧
      (∀ t k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j₀ t k) (d₀ t k) 1) =
        actualOriginQuotientFanVertex S i t k) ∧
      HasDerivAt (fun t =>
        physicalLength (project (actualFiniteShapeRelativeWordSL s (z t) c))) dl 0 ∧
      let b (t : Cell) (k : Fin 3) := d₀ t k * actualFiniteShapePeripheralWord R.val (j₀ t k) *
        (d₀ t k)⁻¹
      let u (t : Cell) (k : Fin 3) :=
        ∑ d ∈ Finset.univ.filter (fun d : Contact[a] => d.val.1 = t), εrate d k
      let v (t : Cell) (k : Fin 3) := deriv (fun t' =>
        actualFiniteShapeUnitLogLambda s (z t') (b t k) (b t (k+1))) 0
      ∑ t, actualOriginCyclicLogLambdaPair (u t) (v t) = -ε * dl := by
  intro c
  let V := conjugator (γ : SL(2, ℝ)) hγ
  obtain ⟨E,L,dl,hE₀,_,hE,hL,hPhysical,hPeriod⟩ :=
    actual_finite_shape_physical_cuff_period_jet hx R γ hγ z hz hBase
  let F (r : ℝ) := V * E r
  obtain ⟨r,N,p,t,e,hMono,hA,hB,hEContact,hIn,hSteps,hClose⟩ :=
    actual_origin_axial_base_wall_contacts_enumerated_by_period S i hf a γ hγ hγWord
  have hMeets (j : Fin (N+1)) :
      ∃ r, klein (V • axis r) ∈ actualOriginLiftedFanTriangle S i (t j) := by
    obtain ⟨y,hy⟩ := exists_between (hMono (show j.castSucc < j.succ by simp [Fin.lt_def]))
    exact ⟨y,interior_subset (hIn j y hy)⟩
  have hBaseRows (q : Cell) (k : Fin 3) :
      ∃ (j : Fin (s.numLeaves+2)) (d : FreeGroup (LeafIndex s)),
        originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val j d 1) =
          actualOriginQuotientFanVertex S i q k := by
    obtain ⟨j,d,hPole,_⟩ := actual_finite_shape_cuff_corner_unit_rows hx R i γ hγ (q,1) k
    exact ⟨j,d,hPole.trans (actual_origin_lifted_base_vertex_eq S i q k)⟩
  choose j₀ d₀ hRows using hBaseRows
  let b (q : Cell) (k : Fin 3) := d₀ q k * actualFiniteShapePeripheralWord R.val (j₀ q k) *
    (d₀ q k)⁻¹
  let v (q : Cell) (k : Fin 3) := deriv (fun r =>
    actualFiniteShapeUnitLogLambda s (z r) (b q k) (b q (k+1))) 0
  have hContactJets (j : Fin (N+1)) := actual_finite_shape_physical_contact_jets hx R i γ hγ
    (t j) (hMeets j) Y T z hz hBase hZ E hE₀ hE ε
  choose v' w' J j₁ d₁ hVertex hPole hRow hLambda using hContactJets
  let w (d : Contact[a]) := w' (e.symm d)
  have hECell (k : Fin (N+1)) : (e k).val.1 = (t k).1 := congrArg Prod.fst (hEContact k)
  have hV (k : Fin (N+1)) : v' k = v (e k).val.1 := by
    rw [hECell k]
    let ρ := (J k).rotation
    funext l
    let m := l - ρ
    have hm : m+ρ = l := sub_add_cancel _ _
    have hm' : (m+1)+ρ = l+1 := by rw [add_right_comm m 1 ρ,hm]
    have hPhysicalJet := hLambda k m
    change HasDerivAt _ (v' k (m+ρ)) 0 at hPhysicalJet
    rw [hm] at hPhysicalJet
    let P (r : ℝ) := Real.log (actualOriginPhysicalLambda
      (actualFiniteShapeUnitCuspAxialRow (T r).val (j₁ k m) (d₁ k m) (F r))
      (actualFiniteShapeUnitCuspAxialRow (T r).val (j₁ k (m+1)) (d₁ k (m+1)) (F r)))
    let q := (t k).1
    let Q (r : ℝ) := actualFiniteShapeUnitLogLambda s (z r) (b q l) (b q (l+1))
    have hEq : P =ᶠ[𝓝 0] Q := by
      apply actual_finite_shape_lifted_side_log_lambda_eventuallyEq hx R i (t k) l (l+1)
        ![j₀ q l,j₀ q (l+1)] ![j₁ k m,j₁ k (m+1)]
        ![d₀ q l,d₀ q (l+1)] ![d₁ k m,d₁ k (m+1)]
        ?_ ?_ Y T z hZ F
      · intro p
        fin_cases p
        · exact hRows q l
        · exact hRows q (l+1)
      · intro p
        fin_cases p
        · exact (hVertex k m).trans (congrArg (actualOriginLiftedFanVertex S i (t k)) hm)
        · exact (hVertex k (m+1)).trans (congrArg (actualOriginLiftedFanVertex S i (t k)) hm')
    have hJet : HasDerivAt Q (v' k l) 0 :=
      (show HasDerivAt P (v' k l) 0 from hPhysicalJet).congr_of_eventuallyEq hEq.symm
    exact hJet.deriv.symm
  have hW (k : Fin (N+1)) : w' k = w (e k) := by
    simp only [w,e.symm_apply_apply]
  have hK (k : Fin (N+1)) := shape_contact_reindex_derivatives (J k) (hV k) (hW k)
  choose K hRot hKRow hKPole using hK
  have hVertex' (k : Fin (N+1)) (l : Fin 3) :
      originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j₁ k l) (d₁ k l) 1) =
        actualOriginLiftedFanVertex S i (t k) (l+(K k).rotation) := by
    rw [hRot k]
    exact hVertex k l
  have hRow' (k : Fin (N+1)) (l : Fin 3) : ∀ᶠ r in 𝓝 0, (K k).row l r =
      actualFiniteShapeUnitCuspAxialRow (T r).val (j₁ k l) (d₁ k l) (F r) := by
    rw [hKRow k]
    exact (hRow k).mono fun _ h => h l
  have hRead (k : Fin (N+1)) (l : Fin 3) :
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ V) (finiteKleinIdeal ((K k).pole l)) =
        actualOriginLiftedFanVertex S i (t k) (l+(K k).rotation) := by
    have hL : (K k).pole l ≠ 0 := by
      fin_cases l
      · exact (K k).firstNegative.ne
      · exact (K k).middleNonzero
      · exact (K k).lastPositive.ne'
    have hP : (K k).pole l = actualOriginCuspRowPosition
        (actualFiniteShapeUnitCuspAxialRow R.val (j₁ k l) (d₁ k l) V) := by
      rw [hKPole k]
      exact hPole k l
    rw [hP]
    exact (shape_row_axial_pole_transport R.val (j₁ k l) (d₁ k l) V (hP ▸ hL)).trans
      (hVertex' k l)
  have hCloseP : p (Fin.last (N+1)) = p 0 + translationLength (γ : SL(2, ℝ)) := by
    rw [hA,hB]
  obtain ⟨hJoin,hLast⟩ := actual_origin_fn_axial_itinerary_shared_corners S i γ hγ p t hMono
    hCloseP hIn hSteps hClose (fun k => (K k).rotation) (fun k => (K k).pole) hRead
    (fun k => (K k).firstLess) (fun k => (K k).lastGreater) (fun k => (K k).firstNegative)
    (fun k => (K k).middleNonzero) (fun k => (K k).lastPositive)
  let u (q : Cell) (k : Fin 3) :=
    ∑ d ∈ Finset.univ.filter (fun d : Contact[a] => d.val.1 = q), w d k
  refine ⟨j₀,d₀,w,dl,N,e,t,fun k => (K k).rotation,fun k => (K k).pole,
    hEContact,hRead,fun j k => (K j).twistReadout k,hRows,hPhysical,?_⟩
  apply actual_finite_shape_cuff_contact_contraction hx R i a e u v w (fun _ _ => rfl) ε dl
    K j₁ d₁ Y T z hZ F c L hL (hPeriod.mono fun _ h => h.2) hRow'
  · intro j k
    have he := hJoin j
    have hMatch : actualOriginLiftedFanVertex S i (t j.castSucc)
        (Exit k + (K j.castSucc).rotation) =
      actualOriginLiftedFanVertex S i (t j.succ)
        ((K j.succ).entryCorners k + (K j.succ).rotation) := by
      let A := actualOriginLiftedFanVertex S i (t j.castSucc)
      let C := actualOriginLiftedFanVertex S i (t j.succ)
      rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 from by decide) k with rfl | rfl
      · exact (congrArg A (shape_contact_exit_zero (K j.castSucc).rotation)).trans
          (he.1.trans (congrArg C (shape_contact_entry_zero (K j.succ))).symm)
      · exact he.2.trans (congrArg C (shape_contact_entry_one (K j.succ))).symm
    exact (hVertex' _ _).trans (hMatch.trans (hVertex' _ _).symm)
  · intro k
    have hc : R.val.cusps.lift.equivalence.symm (actualFiniteShapeWordEquiv x R.val c) = γ := by
      simp only [c,MulEquiv.apply_symm_apply,MulEquiv.symm_apply_apply]
    let G := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
    have hMatch : actualOriginLiftedFanVertex S i (t (Fin.last N))
        (Exit k + (K (Fin.last N)).rotation) =
      G (actualOriginLiftedFanVertex S i (t 0) ((K 0).entryCorners k + (K 0).rotation)) := by
      let A := actualOriginLiftedFanVertex S i (t (Fin.last N))
      let C := fun k => G (actualOriginLiftedFanVertex S i (t 0) k)
      rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 from by decide) k with rfl | rfl
      · exact (congrArg A (shape_contact_exit_zero (K (Fin.last N)).rotation)).trans
          (hLast.1.trans (congrArg C (shape_contact_entry_zero (K 0))).symm)
      · exact hLast.2.trans (congrArg C (shape_contact_entry_one (K 0))).symm
    rw [hc]
    exact (hVertex' _ _).trans (hMatch.trans (congrArg G (hVertex' _ _).symm))

end WP.V5.Brownian.BC.FiniteForestGeometry
