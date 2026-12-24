import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRegluedNativePSLMarking
import Papers.WP.Proof.Local.CutTree.Classical

/-! The original native component catalogue supplies one vertex from
each genuine PSL cut-tree orbit. Noncyclicity and inner restriction
therefore propagate from the actual finite set of marked children. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory MarkedCut
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)

local notation "Γ" => R.val
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "F'" => orderedCut l.group (prescribedNativeTuple Γ l a)
local notation "z" c:max => GlobalFactory.lift l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "hz" c:max => lift_mem l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "V" c:max => originalNativeRegluingChamber R l P κ hi hs hd hf c

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
private theorem original_factory_vertex_of_lift (c : Components l.group F) :
    factoryVertex l.group F (lift l.group F c) (lift_mem l.group F c) = c := by
  unfold factoryVertex
  have h : (⟨WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (lift l.group F c),
      lift_mem l.group F c⟩ : complement l.group F) = representative l.group F c :=
    Subtype.ext (lift_project l.group F c)
  rw [h,representative_spec]

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
private theorem cast_factoryVertex (S T : Finset (Classes.Primitive l.group))
    (h : S = T) (x : ℍ) (hS : x ∈ FiniteCut.cutOpen l.group S)
    (hT : x ∈ FiniteCut.cutOpen l.group T) :
    Equiv.cast (congrArg (Components l.group) h) (factoryVertex l.group S x hS) =
      factoryVertex l.group T x hT := by
  subst T
  rfl

/-- Each actual lifted PSL vertex is a deck translate of its exact
native marked child representative. -/
theorem exists_original_native_regluing_vertex_orbit (v : Vertex Γ a) :
    ∃ (c : Fin (D).components) (d : Deck Γ), v = d • V c := by
  let J := componentEquiv l.group κ hi hs hd hf β
  have hF : F = F' := by rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l κ]
  let E := (Equiv.cast (congrArg (Components l.group) hF)).trans
    (originalNativeCutDownstairsVertexEquiv Γ l a)
  let c := J (E.symm (downstairsComponent Γ a v))
  have hAt (j : Fin (D).components) :
      E (J.symm j) = downstairsComponent Γ a (V j) := by
    have hZ : z j ∈ componentRegion Γ a (V j) := by
      unfold originalNativeRegluingChamber
      exact ⟨_,rfl⟩
    have hEq : factoryVertex l.group F (z j) (hz j) = J.symm j :=
      original_factory_vertex_of_lift R l κ (J.symm j)
    have h' := originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l a (V j) (z j) hZ
    have hCast := cast_factoryVertex R l F F' hF (z j) (hz j)
      ((prescribedNativeTuple_cutOpen Γ l a).symm ▸ hZ.1)
    rw [← hEq]
    change originalNativeCutDownstairsVertexEquiv Γ l a
      (Equiv.cast (congrArg (Components l.group) hF) (factoryVertex l.group F (z j) (hz j))) = _
    rw [hCast]
    exact h'
  have hC : downstairsComponent Γ a (V c) = downstairsComponent Γ a v :=
    (hAt c).symm.trans (by dsimp [c]; rw [J.symm_apply_apply,E.apply_symm_apply])
  obtain ⟨d,hd⟩ := (Classical.downstairs_component_orbit Γ a
    (nativeReferencePSLAxes_simple Γ l κ hs hd) (V c) v).mp hC
  exact ⟨c,d,hd.symm⟩

/-- A deck translate of a native noncyclic vertex has a noncyclic
actual stabilizer. -/
theorem original_native_regluing_stabilizers_noncyclic
    (hNoncyc : ∀ c : Fin (D).components, ¬IsCyclic (componentStabilizer Γ a (V c)))
    (v : Vertex Γ a) : ¬IsCyclic (componentStabilizer Γ a v) := by
  obtain ⟨c,d,he⟩ := exists_original_native_regluing_vertex_orbit R l P κ hi hs hd hf v
  rw [he]
  let C := componentStabilizer Γ a (V c)
  let K := componentStabilizer Γ a (d • V c)
  let g := (MulAut.conj d).toMonoidHom.comp C.subtype
  have hIncl (u : C) : g u ∈ K := by
    apply (mem_componentStabilizer_iff Γ a (d • V c) (g u)).mpr
    have hu := (mem_componentStabilizer_iff Γ a (V c) u.val).mp u.property
    change u.val • V c = V c at hu
    change (d*u.val*d⁻¹) • (d • V c) = d • V c
    simp only [mul_smul,inv_smul_smul,hu]
  let e := g.codRestrict K hIncl
  intro hC
  let : IsCyclic K := hC
  have hInj : Function.Injective e := fun u w h =>
    Subtype.ext ((MulAut.conj d).injective (congrArg Subtype.val h))
  exact hNoncyc c (isCyclic_of_injective e hInj)

/-- Being inner on the finite original marked child groups implies
being inner on every actual lifted vertex stabilizer. -/
theorem original_native_regluing_inner_on_all_vertices
    (f : MulAut (Deck Γ))
    (hInner : ∀ c : Fin (D).components, ∃ b : Deck Γ,
      ∀ e : Deck Γ, e • V c = V c → f e = b * e * b⁻¹)
    (v : Vertex Γ a) :
    ∃ b : Deck Γ, ∀ e : Deck Γ, e • v = v → f e = b * e * b⁻¹ := by
  obtain ⟨c,d,hv⟩ := exists_original_native_regluing_vertex_orbit R l P κ hi hs hd hf v
  obtain ⟨b,hb⟩ := hInner c
  refine ⟨f d*b*d⁻¹,fun e he => ?_⟩
  rw [hv] at he
  let u := d⁻¹*e*d
  have hu : u • V c = V c := by
    dsimp only [u]
    rw [mul_smul,mul_smul,he,inv_smul_smul]
  have hEq : e = d*u*d⁻¹ := by dsimp only [u]; group
  calc
    f e = f d * f u * (f d)⁻¹ := by rw [← map_inv,← map_mul,← map_mul,← hEq]
    _ = (f d*b*d⁻¹)*e*(f d*b*d⁻¹)⁻¹ := by rw [hb u hu,hEq]; group

end WP.V5.Local.CutTree
