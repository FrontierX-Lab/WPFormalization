import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedCuspVertex
import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberMarkedGenus

/-! The raw original vertex genus is fixed by the actual transported
peripheral count and the marked native effective piece groups. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 720000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1.DisjointCarriers WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.FiniteCut (pieceDomain cutOpen)

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (cut : Fin m → PSLAxis Γ) (hs : IsSimpleCut Γ cut)
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (f : MulAut (Deck Γ)) (E : Vertex Γ cut ≃ Vertex Γ cut)
  (hE : ∀ g : Deck Γ, ∀ c : Vertex Γ cut,
    E (componentAction Γ cut g c) = componentAction Γ cut (f g) (E c))

local notation "κ" => prescribedNativeTuple Γ l cut
local notation "U" => orderedCut l.group κ
local notation "hsU" => orderedCut_simple l.group κ (prescribedNativeTuple_simple_disjoint Γ l cut hs).2.1
local notation "hdU" => orderedCut_disjoint l.group κ (prescribedNativeTuple_simple_disjoint Γ l cut hs).2.2
local notation "V" => originalNativeMarkedVertexEquiv Γ l cut hs f E hE

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
private theorem factoryVertex_of_actual_lift (v : Components l.group U) :
    factoryVertex l.group U (lift l.group U v) (lift_mem l.group U v) = v := by
  unfold factoryVertex
  have h : (⟨WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (lift l.group U v),
      lift_mem l.group U v⟩ : complement l.group U) = representative l.group U v :=
    Subtype.ext (lift_project l.group U v)
  rw [h,representative_spec]

/-- The original factory vertices have equal genuine genus once their
physical boundary counts agree under the marked actual chamber transport. -/
theorem originalNativeMarkedVertexEquiv_genus_of_boundary_count
    (G : ℍ ≃ₜ ℍ) (hG : ∀ (g : Deck Γ) (z : ℍ), G ((g : PSL2) • z) = (f g : PSL2) • G z)
    (v : Components l.group U)
    (hCount : (bordered l.group U hf hsU hdU v).cusps + (bordered l.group U hf hsU hdU v).boundaries =
      (bordered l.group U hf hsU hdU ((V) v)).cusps + (bordered l.group U hf hsU hdU ((V) v)).boundaries) :
    (bordered l.group U hf hsU hdU v).genus = (bordered l.group U hf hsU hdU ((V) v)).genus := by
  let v' := (V) v
  let z := lift l.group U v
  let w := lift l.group U v'
  have hz : z ∈ FiniteCut.cutOpen l.group U := lift_mem l.group U v
  have hw : w ∈ FiniteCut.cutOpen l.group U := lift_mem l.group U v'
  have hzPsl : z ∈ CutTree.cutOpen Γ cut := (prescribedNativeTuple_cutOpen Γ l cut) ▸ hz
  have hwPsl : w ∈ CutTree.cutOpen Γ cut := (prescribedNativeTuple_cutOpen Γ l cut) ▸ hw
  let c : Vertex Γ cut := .mk (⟨z,hzPsl⟩ : CutPoint Γ cut)
  let c' : Vertex Γ cut := .mk (⟨w,hwPsl⟩ : CutPoint Γ cut)
  have hzC : z ∈ componentRegion Γ cut c := ⟨hzPsl,rfl⟩
  have hwC : w ∈ componentRegion Γ cut c' := ⟨hwPsl,rfl⟩
  obtain ⟨y,hy⟩ := componentRegion_nonempty Γ cut (E c)
  let hy' := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hy.1
  have hY := originalNativeMarkedVertexEquiv_factoryVertex Γ l cut hs f E hE c z y hzC hy
  change (V) (factoryVertex l.group U z hz) = factoryVertex l.group U y hy' at hY
  rw [factoryVertex_of_actual_lift Γ l cut v] at hY
  have hD₁ := originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l cut (E c) y hy
  have hD₂ := originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l cut c' w hwC
  change originalNativeCutDownstairsVertexEquiv Γ l cut (factoryVertex l.group U y hy') = _ at hD₁
  change originalNativeCutDownstairsVertexEquiv Γ l cut (factoryVertex l.group U w hw) = _ at hD₂
  rw [← hY] at hD₁
  rw [factoryVertex_of_actual_lift Γ l cut v'] at hD₂
  obtain ⟨d,hd⟩ := (Classical.downstairs_component_orbit Γ cut hs (E c) c').mp (hD₁.symm.trans hD₂)
  let E' := E.trans (componentAction Γ cut d)
  let f' := f.trans (MulAut.conj d)
  let G' := G.trans (Homeomorph.smul (d : PSL2))
  have hE' (g : Deck Γ) (k : Vertex Γ cut) :
      E' (componentAction Γ cut g k) = componentAction Γ cut (f' g) (E' k) := by
    change d • E (componentAction Γ cut g k) = (d*f g*d⁻¹) • (d • E k)
    rw [hE,mul_smul,mul_smul,inv_smul_smul]
    rfl
  have hG' (g : Deck Γ) (p : ℍ) : G' ((g : PSL2) • p) = (f' g : PSL2) • G' p := by
    change (d : PSL2) • G ((g : PSL2) • p) = (((d*f g*d⁻¹ : Deck Γ) : PSL2)) • ((d : PSL2) • G p)
    simp only [hG,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul]
  have hwE : w ∈ componentRegion Γ cut (E' c) := by
    change w ∈ componentRegion Γ cut (componentAction Γ cut d (E c))
    rwa [hd]
  let L := originalMarkedNativePieceEquiv Γ l cut f' E' hE' c z w hzC hwE
  exact native_chamber_genus_eq_of_full_piece_marking l.group l.group U U hf hf hsU hdU hsU hdU z hz w hw G' L
    (originalMarkedNativePieceEquiv_action Γ l cut f' E' hE' c z w hzC hwE G' hG') hCount

end WP.V5.Local.CutTree
