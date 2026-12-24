import Papers.WP.Proof.Local.CutTree.NativeDualTree
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallPermutation
import Papers.WP.Proof.Local.CyclicTupleUnfolding.PrimitiveGroup
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TreeRetwistDeckTransport

/-! A marking inner on every actual vertex stabilizer has directed
comparison words in the primitive cyclic wall groups. The whole marking is
recovered by the original lifted tree holonomy with these words. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.RootClosed WP.V5.Stage1.CyclicUnfold

section GroupAction

variable {G V : Type*} [Group G] [MulAction G V] (f : G ≃* G) (q : V → G)
  (hInner : ∀ v d, d • v = v → f d = q v * d * (q v)⁻¹)

include hInner in
/-- A nonabelian vertex stabilizer determines its inner conjugator
uniquely, so the conjugators transform by the full original marking. -/
private theorem innerVertexConjugator_covariant
    (hCentral : ∀ (v : V) (g : G), (∀ d : G, d • v = v → Commute g d) → g = 1) (g : G) (v : V) :
    f g * q v = q (g • v) * g := by
  let b := (q (g • v)) * g
  let a := f g * q v
  let u := b⁻¹ * a
  have hComm (d : G) (hd : d • v = v) : Commute u d := by
    have hD : (g*d*g⁻¹) • (g • v) = g • v := by
      simp only [mul_smul, inv_smul_smul, hd]
    have h₀ : f (g*d*g⁻¹) = a * d * a⁻¹ := by
      rw [map_mul,map_mul,map_inv,hInner v d hd]
      dsimp only [a]
      group
    have h₁ : f (g*d*g⁻¹) = b * d * b⁻¹ := by
      rw [hInner (g • v) _ hD]
      dsimp only [b]
      group
    have hU : u*d*u⁻¹ = d := by
      calc
        _ = b⁻¹*(a*d*a⁻¹)*b := by dsimp only [u]; group
        _ = _ := by rw [← h₀,h₁]; group
    change u*d = d*u
    calc
      _ = (u*d*u⁻¹)*u := by group
      _ = _ := by rw [hU]
  have hU := hCentral v u hComm
  change a = b
  calc
    _ = b*u := by dsimp only [u]; group
    _ = _ := by rw [hU,mul_one]

include hInner in
/-- At two fixed endpoints, the change of the vertex conjugator
commutes with every element of their common edge stabilizer. -/
private theorem innerVertexConjugator_commute_edge {v w : V} (d : G)
    (hv : d • v = v) (hw : d • w = w) :
    Commute d ((q v)⁻¹*q w) := by
  have h := (hInner v d hv).symm.trans (hInner w d hw)
  change d*((q v)⁻¹*q w) = ((q v)⁻¹*q w)*d
  calc
    _ = (q v)⁻¹*(q v*d*(q v)⁻¹)*q w := by group
    _ = _ := by rw [h]; group

omit [MulAction G V] in
private theorem treeWalkProduct_inner_frames {T : SimpleGraph V} (v w : V) (p : T.Walk v w) :
    treeWalkProduct (fun v w => (q v)⁻¹*q w) p = (q v)⁻¹*q w := by
  induction p with
  | nil => rw [treeWalkProduct_nil, inv_mul_cancel]
  | cons h p ih => rw [treeWalkProduct_cons,ih]; group

end GroupAction

variable (Γ : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Γ)
  (hS : IsSimpleCut Γ cut)

local notation "V" => Vertex Γ cut

private theorem native_chamber_centralizer_eq_one (v : V)
    (hNoncyc : ¬ IsCyclic (componentStabilizer Γ cut v)) (g : Deck Γ)
    (hComm : ∀ d : Deck Γ, d • v = v → Commute g d) :
    g = 1 := by
  by_contra hn
  let _ : DiscreteTopology (Deck Γ) := Γ.property.1
  let _ : IsCancelSMul (Deck Γ) ℍ :=
    UniformPrimitiveProof.free_psl_of_discrete_torsionFree Γ.val.group Γ.property.2
  have hn' : (g : PSL2) ≠ 1 := fun hg => hn (Subtype.ext hg)
  obtain ⟨a,_,_,hCentral⟩ :=
    WP.V5.ClassicalFuchsian.exists_cyclic_centralizer (Deck Γ) (g : PSL2) g.property hn'
  let H := componentStabilizer Γ cut v
  let incl : H →* PSL2 := (Deck Γ).subtype.comp H.subtype
  have hMem (h : H) : incl h ∈ Subgroup.zpowers a := by
    have hc := hComm h.val ((mem_componentStabilizer_iff Γ cut v h.val).mp h.property)
    exact (hCentral (h.val : PSL2) h.val.property).mp
      (congrArg (fun d : Deck Γ => (d : PSL2)) hc.eq)
  let f := incl.codRestrict (Subgroup.zpowers a) hMem
  have hInj : Function.Injective f := by
    intro h₁ h₂ he
    exact Subtype.ext (Subtype.ext (congrArg (fun y : Subgroup.zpowers a => (y : PSL2)) he))
  exact hNoncyc (isCyclic_of_injective f hInj)

/-- Every actual edge carries an integer power of that same primitive
cuff, and these directed powers record the whole kernel marking after
one common change of basepoint. -/
theorem original_cut_inner_marking_kernel_holonomy
    (hNoncyc : ∀ v : V, ¬ IsCyclic (componentStabilizer Γ cut v))
    (f : Deck Γ ≃* Deck Γ) (q : V → Deck Γ)
    (hInner : ∀ v (d : Deck Γ), d • v = v → f d = q v * d * (q v)⁻¹)
    (o : V) :
    let E := dualGraph Γ cut
    let w := fun (v u : V) => (q v)⁻¹ * q u
    (∀ v u, E.Adj v u → ∃ (i : Fin r) (a : Deck Γ) (n : ℤ),
      edgeStabilizer Γ cut v u = Subgroup.zpowers (a * (cut i).deck * a⁻¹) ∧
        w v u = (a * (cut i).deck * a⁻¹)^n) ∧
    (∀ g : Deck Γ, ∀ v u : V, w (g • v) (g • u) = g * w v u * g⁻¹) ∧
    ∀ g : Deck Γ, (q o)⁻¹*f g*q o =
      treePathProduct (native_dualGraph_isTree Γ cut hS) w o (g • o) * g := by
  let E := dualGraph Γ cut
  let w := fun (v u : V) => (q v)⁻¹ * q u
  have hCov := innerVertexConjugator_covariant f q hInner
    (fun v => native_chamber_centralizer_eq_one Γ cut v (hNoncyc v))
  refine ⟨?_,?_,?_⟩
  · intro v u h
    obtain ⟨i,a,hEdge⟩ := native_edge_stabilizer_primitive Γ cut hS v u h
    let d := a * (cut i).deck * a⁻¹
    have hD : d ∈ edgeStabilizer Γ cut v u := hEdge.symm ▸ Subgroup.mem_zpowers d
    have hV := (mem_componentStabilizer_iff Γ cut v d).mp hD.1
    have hU := (mem_componentStabilizer_iff Γ cut u d).mp hD.2
    have hPrim : NativePrimitive Γ d :=
      primitive_map (MulAut.conj a) (cut i).deck (axis_native_primitive Γ (cut i))
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp
      (primitive_centralizer_mem Γ d hPrim (w v u)
        (innerVertexConjugator_commute_edge f q hInner d hV hU))
    exact ⟨i,a,n,hEdge,hn.symm⟩
  · intro g v u
    change (q (g • v))⁻¹ * q (g • u) = g * ((q v)⁻¹ * q u) * g⁻¹
    have hQ (v : V) : q (g • v) = f g*q v*g⁻¹ := by rw [hCov g v,mul_inv_cancel_right]
    rw [hQ v,hQ u]
    group
  · intro g
    let hTree := native_dualGraph_isTree Γ cut hS
    have hAnti (v u : V) (_ : E.Adj v u) : w u v = (w v u)⁻¹ := by
      dsimp only [w]
      group
    let p := (hTree.existsUnique_path o (g • o)).exists.choose
    rw [treePathProduct_eq_walk hTree w hAnti p, treeWalkProduct_inner_frames q]
    calc
      _ = (q o)⁻¹*(f g*q o) := by group
      _ = _ := by rw [hCov g o]; group

include hS in
/-- The directed powers on the lifted tree are determined by one
integer at each original cuff, with opposite exponents in the two
directions. Each lifted edge is a translate of the recorded edge. -/
theorem original_cut_inner_marking_kernel_period_vector
    (hNoncyc : ∀ v : V, ¬ IsCyclic (componentStabilizer Γ cut v))
    (f : Deck Γ ≃* Deck Γ) (q : V → Deck Γ)
    (hInner : ∀ v (d : Deck Γ), d • v = v → f d = q v * d * (q v)⁻¹) :
    ∃ (left right : Fin r → V) (n : Fin r → ℤ),
      (∀ i, (dualGraph Γ cut).Adj (left i) (right i)) ∧
      (∀ i (d : Deck Γ),
        (q (d • left i))⁻¹*q (d • right i) = (d*(cut i).deck*d⁻¹)^(n i)) ∧
      ∀ v w, (dualGraph Γ cut).Adj v w →
        ∃ (i : Fin r) (d : Deck Γ),
          (v = d • left i ∧ w = d • right i) ∨ (v = d • right i ∧ w = d • left i) := by
  classical
  let L (i : Fin r) := orderedLiftedWall Γ cut i 1
  choose left right hNe hLeft hRight hWall using
    fun i => native_wall_has_adjacent_edge Γ cut hS (L i)
  have hEdge (i : Fin r) :
      edgeStabilizer Γ cut (left i) (right i) = Subgroup.zpowers (cut i).deck := by
    refine (hWall i).symm.trans ?_
    simpa only [one_mul,inv_one,mul_one] using
      wallStabilizer_eq_primitive_zpowers Γ cut (L i) i 1 rfl
  have hE (i : Fin r) : ∃ n : ℤ, (q (left i))⁻¹*q (right i) = (cut i).deck^n := by
    let d := (cut i).deck
    have hD : d ∈ edgeStabilizer Γ cut (left i) (right i) := by
      rw [hEdge i]
      exact Subgroup.mem_zpowers d
    have hL := (mem_componentStabilizer_iff Γ cut (left i) d).mp hD.1
    have hR := (mem_componentStabilizer_iff Γ cut (right i) d).mp hD.2
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp
      (primitive_centralizer_mem Γ d (axis_native_primitive Γ (cut i))
        ((q (left i))⁻¹*q (right i)) (innerVertexConjugator_commute_edge f q hInner d hL hR))
    exact ⟨m,hm.symm⟩
  choose n hn using hE
  refine ⟨left,right,n,fun i => ⟨hNe i,L i,hLeft i,hRight i⟩,?_,?_⟩
  · intro i d
    obtain ⟨_,hCov,_⟩ :=
      original_cut_inner_marking_kernel_holonomy Γ cut hS hNoncyc f q hInner (left i)
    have hW := hCov d (left i) (right i)
    change (q (d • left i))⁻¹*q (d • right i) = d*((q (left i))⁻¹*q (right i))*d⁻¹ at hW
    rw [hW,hn i]
    exact map_zpow (MulAut.conj d) (cut i).deck (n i)
  · rintro v w ⟨hvw,M,hv,hw⟩
    obtain ⟨i,d,hM⟩ := M.property
    have hEq : moveWall Γ cut d (L i) = M := by
      rw [show L i = orderedLiftedWall Γ cut i 1 from rfl,moveWall_orderedLiftedWall,mul_one]
      exact Subtype.ext hM.symm
    have hL := moveWall_frontier Γ cut d (L i) (hLeft i)
    have hR := moveWall_frontier Γ cut d (L i) (hRight i)
    rw [hEq] at hL hR
    have hLR : d • left i ≠ d • right i := (MulAction.injective d).ne (hNe i)
    have hSides (x : V) (hx : M.val ⊆ frontier (componentRegion Γ cut x)) :
        x = d • left i ∨ x = d • right i := by
      by_contra! h
      have h₀ := positiveChamber_ne_of_common_wall Γ cut hS M h.1 hx hL
      have h₁ := positiveChamber_ne_of_common_wall Γ cut hS M h.2 hx hR
      have h₂ := positiveChamber_ne_of_common_wall Γ cut hS M hLR hL hR
      tauto
    refine ⟨i,d,?_⟩
    rcases hSides v hv with hl | hr
    · exact Or.inl ⟨hl,(hSides w hw).resolve_left (fun h => hvw (hl.trans h.symm))⟩
    · exact Or.inr ⟨hr,(hSides w hw).resolve_right (fun h => hvw (hr.trans h.symm))⟩

end WP.V5.Local.CutTree
