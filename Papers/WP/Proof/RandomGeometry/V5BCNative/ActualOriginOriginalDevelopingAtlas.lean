import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDecodedPairing
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginBCDevelopingStep
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginTransportedFoldGeneration
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginDelaunaySeamOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Addresses
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.PositiveAngles

/-! The original lifted physical quotient gives the exact BC developing
atlas of its decoded strict finite tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.SideDevelopment
open WP.V5.Brownian.BC.CyclicReroot WP.V5.Brownian.BC.VertexRoot

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Null" => ActualOriginNullFanCell S i
local notation "Side" => ActualOriginQuotientDirectedSide S i

private abbrev finiteAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  OrbitSurface.area Γ univ ≠ ⊤

private abbrev genusZeroAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2)

local notation "FiniteArea" => finiteAreaProp S
local notation "GenusZeroArea" => genusZeroAreaProp S

/-- The arclength centre of a decoded vertex is the centre of the
original physical relative lambda triple in that incoming frame. -/
theorem actual_origin_decoded_vertex_centre_eq_physical
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
    let k := actualOriginDecodedIncomingSide S i hn hf hArea h root
    ∀ (v : Vertex (.inl t.val)) (j : Fin 3), vertexCentre (.inl t.val) v j =
      sideCentre (actualOriginRelativeBCSideLambdas S i (E v) (k (E v))) j := by
  intro t E k v j
  let c : Code := .inl t.val
  have hv := actual_origin_decoded_vertex_angles_eq_physical S i hn hf hArea h root v
  change vertexAngles c v =
    match E v with
    | .inl u => some (actualOriginPositiveCellAngles S i u
        (actualOriginParentSide S i hn hf hArea h root u))
    | .inr _ => none at hv
  rcases he : E v with u | u
  · rw [he] at hv
    let ab := actualOriginPositiveCellAngles S i u
      (actualOriginParentSide S i hn hf hArea h root u)
    change vertexAngles c v = some ab at hv
    change vertexCentre c v j = sideCentre (headLambdas ab) j
    have hL (r : Fin 3) : vertexLambdas c v r = incomingLambda c v * headLambdas ab r :=
      actual_vertexLambdas_head c v ab hv r
    have hPos (r : Fin 3) : 0 < headLambdas ab r := by
      have hp := vertexLambdas_positive c t.property v r
      rw [hL] at hp
      exact pos_of_mul_pos_right hp (Real.exp_pos _).le
    have hEq : vertexLambdas c v = scaleTriple (incomingLambda c v) (headLambdas ab) :=
      funext hL
    unfold vertexCentre
    rw [hv,hEq]
    exact sideCentre_scale _ _ (Real.exp_pos _) hPos j
  · rw [he] at hv
    change vertexAngles c v = none at hv
    change vertexCentre c v j = sideCentre (fun _ => 1) j
    unfold vertexCentre
    rw [hv,actual_origin_BC_sideCentre_eq_log_ratio _ (fun _ => one_pos)]
    simp

/-- The exact PSL coordinate change chosen to give the original physical
root chart the normalization required by the BC developing atlas. -/
def actualOriginDevelopingRootChange (root : Null) : PSL2 :=
  (QuotientGroup.mk (actualOriginCyclicCornerFrame S i (.inr root) 0) : PSL2)⁻¹

set_option maxHeartbeats 1450000 in
-- The exact comparison uses the original gauge on the actual dependent paired side carrier.
/-- The compatible originals of the physical lifted triangles, after a
single root normalization, form the literal developing atlas. -/
theorem actual_origin_original_developing_atlas
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null)
    (p : Cell → Γ) (hRoot : p (.inr root) = 1)
    (hGauge : ∀ (s : Side), ActualOriginReducedSide S i s →
      p (actualOriginQuotientSideMate S i hf s).1 =
        p s.1 * actualOriginSideDeckTransition S i hf s) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
    let k := actualOriginDecodedIncomingSide S i hn hf hArea h root
    ∃ D : DevelopingAtlas (.inl t.val), ∀ v,
      D.chart v = actualOriginDevelopingRootChange S i root *
        QuotientGroup.mk ((p (E v) : SL(2, ℝ)) *
          actualOriginCyclicCornerFrame S i (E v) (k (E v))) := by
  intro t E k
  let c : Code := .inl t.val
  let m (U : SL(2, ℝ)) := (QuotientGroup.mk U : PSL2)
  let C := actualOriginDevelopingRootChange S i root
  let F (v : Vertex c) :=
    C * m ((p (E v) : SL(2, ℝ)) * actualOriginCyclicCornerFrame S i (E v) (k (E v)))
  have hF : F (rootVertex c) = 1 := by
    have he : E (rootVertex c) = (.inr root : Cell) :=
      actual_origin_decoded_vertex_equiv_root S i hn hf hArea h root
    dsimp only [F]
    rw [he,hRoot,Subgroup.coe_one,one_mul]
    exact inv_mul_cancel _
  refine ⟨⟨F,hF,?_⟩,fun _ => rfl⟩
  intro v w j l x hs
  let s : Side := (E v,k (E v)+j)
  let q := actualOriginQuotientSideMate S i hf s
  let d := actualOriginSideDeckTransition S i hf s
  let Q := actualOriginCyclicCornerFrame S i (E v) (k (E v))
  let R := actualOriginCyclicCornerFrame S i (E w) (k (E w))
  obtain ⟨hReduced,hPair⟩ :=
    actual_origin_decoded_adjacent_sides S i hn hf hArea h root v w j l hs
  change q = (E w,k (E w)+l) at hPair
  have hP : p (E w) = p (E v) * d := by
    have he := hGauge s hReduced
    change p q.1 = _ at he
    rw [hPair] at he
    exact he
  have hJ : s.2-k (E v) = j := by change k (E v)+j-k (E v) = j; abel
  have hMark := actual_origin_physical_developing_step S i hf h s (k (E v)) (k (E w))
  simp only at hMark
  change m (Q⁻¹ * (d : SL(2, ℝ)) * actualOriginCyclicCornerFrame S i q.1 (k (E w))) =
    sideFrame (s.2-k (E v)) * reversal
      (sideCentre (actualOriginRelativeBCSideLambdas S i (E v) (k (E v))) (s.2-k (E v)) +
       sideCentre (actualOriginRelativeBCSideLambdas S i q.1 (k (E w))) (q.2-k (E w))) *
      (sideFrame (q.2-k (E w)))⁻¹ at hMark
  rw [hPair,hJ] at hMark
  have hL : k (E w)+l-k (E w) = l := by abel
  simp only [hL] at hMark
  rw [←actual_origin_decoded_vertex_centre_eq_physical S i hn hf hArea h root v j,
    ←actual_origin_decoded_vertex_centre_eq_physical S i hn hf hArea h root w l] at hMark
  let a := vertexCentre c v j + vertexCentre c w l
  have hStep : m (Q⁻¹ * (d : SL(2, ℝ)) * R) = developingStep j l a := by
    rw [developingStep,seamMap,mul_inv_rev,mul_inv_rev,inv_inv,actual_side_reversal_inv_eq_self]
    simpa only [mul_assoc] using hMark
  have hFW : F w = F v * developingStep j l a := by
    change C * m ((p (E w) : SL(2, ℝ))*R) = (C * m ((p (E v) : SL(2, ℝ))*Q)) * _
    rw [←hStep,hP,Subgroup.coe_mul]
    dsimp only [m]
    simp only [QuotientGroup.mk_mul,QuotientGroup.mk_inv]
    group
  change F v • sidePoint j x = F w • sidePoint l (a-x)
  rw [hFW,←seamMap_smul j l a x,developingStep,←mul_smul,mul_assoc,inv_mul_cancel,mul_one]

end WP.V5.Brownian.BC
