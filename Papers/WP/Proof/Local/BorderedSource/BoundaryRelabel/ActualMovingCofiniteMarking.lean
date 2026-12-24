import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMovingLengthRegluing
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedEmptyCutMarking

/-! Lift the exact moving raw graph to the actual marked cofinite space
using its original positive marking and its transported cusp word system. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CoreCover WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.Topology.PlaneIsotopy
open WP.Geometry.HyperbolicModel.Axial GraphSeam

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, PieceRepresentation W₀ D st (x t).val c} {τ : X → Fin r → ℝ}
  (F : ∀ t, PrescribedGraphFrames W₀ D st (x t) (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)).reference.val),
    Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2))

local notation "Q[" t "]" => (fun c => q c t)
local notation "A₀" => continuousPrescribedLengthAlgebra F hρ hF σ hσ q
local notation "B[" t "]" => (F t).nativeAlgebra Q[t]
local notation "G[" t "]" => (F t).nativeGeometry Q[t]
local notation "K[" t ";" c "]" => closure ((G[t]).interior c)
local notation "V[" e "]" => D.edgeVertex e
local notation "L[" t ";" e ";" a "]" => (q (V[e]) t • conjugateAxis ((F t).frame e.1 e.2) a)
local notation "U[" t ";" c ";" a "]" => (q c t * (ρ t c).val.hom a * (q c t)⁻¹)

variable (root : Fin D.components)
  (hPaths : ∀ a b, ∃ z : Word (continuousPrescribedLengthAlgebra F hρ hF σ hσ q) a b, z.eval = 1)

local notation "m[" t "]" => continuousPrescribedLengthEquiv F hρ hF σ hσ q root hPaths t

local notation "E[" s ";" t "]" => prescribedLengthGraphBetween F hρ hF σ hσ q root hPaths s t
local notation "p[" t ";" j "]" => placedCuspDeck (ρ := ρ t) Q[t] j

/-- The named peripheral word is the same original vertex word at all
parameters, before passing to any conjugacy quotient. -/
def movingPlacedCusp (t : X) (j : Fin n) : generated B[t] :=
  vertexInGenerated (A := B[t]) (D.cuspVertex j)
    ⟨p[t;j],(F t).placedCuspDeck_mem Q[t] j⟩

theorem prescribedLengthGraphBetween_moving_cusp (s t : X) (j : Fin n) :
    E[s;t] (movingPlacedCusp F q s j) = movingPlacedCusp F q t j := by
  let c := D.cuspVertex j
  let b := (pieceReference W₀ D st c).generator (prescribedCuspSlot D j)
  let a := continuousPrescribedVertex hρ q c b
  let z : generated A₀ := ⟨a,Subgroup.subset_closure (Or.inl ⟨c,⟨b,rfl⟩⟩)⟩
  have hz (v : X) : (m[v]) z = movingPlacedCusp F q v j := by
    apply Subtype.ext
    rfl
  change (m[t]) ((m[s]).symm (movingPlacedCusp F q s j)) = _
  rw [← hz s,MulEquiv.symm_apply_apply,hz t]

/-- An exact positive comparison of the literal groups, starting with
the original geometric and cusp words, realizes the same continuous
raw family in the actual fully marked cofinite space. -/
theorem exists_actual_marked_continuous_cofinite_graph
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n)
    (hRoot : q root = 1) (s : X) (e : Deck R.val ≃* generated B[s])
    (H : ℍ ≃ₜ ℍ) (hH : IsotopicToIdentity H)
    (hBase : ∀ (a : Deck R.val) z, H ((a : PSL2) • z) = (e a).val • H z)
    (hCusp : ∀ i : Fin n, ∃ b : generated B[s],
      e (P.generator i) = b * movingPlacedCusp F q s i * b⁻¹ ∨
      e (P.generator i) = b * (movingPlacedCusp F q s i)⁻¹ * b⁻¹)
    (hMove : ∀ t, ∃ T : ℍ ≃ₜ ℍ, IsotopicToIdentity T ∧
      ∀ (a : generated B[s]) z, T (a.val • z) = (E[s;t] a).val • T z) :
    ∃ f : X → FN.MarkedRepresentation P, Continuous f ∧
      ∀ t, (f t).val = continuousPrescribedLengthRepresentation F hρ hF σ hσ q R
        root hPaths s e t := by
  let u := continuousPrescribedLengthRepresentation F hρ hF σ hσ q R root hPaths s e
  have hAdm (t : X) : FN.Admissible P (u t) := by
    have hP := continuous_prescribed_length_identity_paths F hρ hF σ hσ q hPaths t
    have htRoot : q root t = 1 := congrArg (fun w : C(X, PSL2) => w t) hRoot
    obtain ⟨Γ,cut,hDeck,hCore,_,_,_,C,Q,hC,hQ⟩ := (F t).actual_cofinite_parent_marked_geometry
      Q[t] (original_childCuffAtlas (ρ := ρ t)) root htRoot hP
    obtain ⟨hInjective,hRange⟩ :=
      continuous_prescribed_length_representation_exact_range F hρ hF σ hσ q R root hPaths s e t
    have hEq (a : Deck R.val) : (u t).hom a = (E[s;t] (e a)).val := rfl
    obtain ⟨T,hT,hAct⟩ := hMove t
    have hGeom : HasGeometricMarking R (u t) := by
      refine ⟨H.trans T,plane_isotopicToIdentity_composition hH hT,fun a z => ?_⟩
      change T (H ((a : PSL2) • z)) = (u t).hom a • T (H z)
      rw [hBase,hAct,hEq]
    refine actual_cofinite_representation_admissible_of_marking_and_cusps Γ R P Q hCore
      (u t) hInjective (hRange.trans hDeck.symm) hGeom ?_
    intro i
    obtain ⟨b,hb⟩ := hCusp i
    let d : Deck Γ.val := ⟨(E[s;t] b).val,hDeck.symm ▸ (E[s;t] b).property⟩
    have hCuspWord := prescribedLengthGraphBetween_moving_cusp F hρ hF σ hσ q root hPaths s t i
    have hName : (movingPlacedCusp F q t i).val = (Q.generator i : PSL2) := (hQ i).symm
    refine ⟨d,?_⟩
    rw [hEq]
    rcases hb with hb | hb
    · left
      have h := congrArg (fun a : generated B[s] => (E[s;t] a).val) hb
      simpa only [map_mul,map_inv,hCuspWord,Subgroup.coe_mul,Subgroup.coe_inv,hName] using h
    · right
      have h := congrArg (fun a : generated B[s] => (E[s;t] a).val) hb
      simpa only [map_mul,map_inv,hCuspWord,Subgroup.coe_mul,Subgroup.coe_inv,hName] using h
  let f (t : X) : FN.MarkedRepresentation P := ⟨u t,hAdm t⟩
  have hU : Continuous u := continuous_induced_rng.mpr (continuous_pi fun d =>
    continuous_prescribed_length_representation_word F hρ hF σ hσ q R root hPaths s e d)
  exact ⟨f,hU.subtype_mk _,fun _ => rfl⟩

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
