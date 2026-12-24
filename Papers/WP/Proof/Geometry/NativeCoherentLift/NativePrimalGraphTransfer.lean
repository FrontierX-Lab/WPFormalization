import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeQuotientMonodromy
import Papers.WP.Proof.Topology.FiniteGraph.RootedTransfers

/-! The primal graph edge assignment projects to the actual original
covering monodromy, checked on every original based edge loop. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open Set Topology RelCWComplex
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation WP.Topology.FiniteGraphPI1

/-- The genuine inverse-projective native monodromy reads the inverse of
an actual lifted loop's original deck endpoint. -/
theorem nativeSurface_monodromy_eq_inv_of_lift
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ) (z : ℍ) (a : Γ)
    (γ : Path (projection (nativeSurfaceGroup Γ hTF) z) (projection (nativeSurfaceGroup Γ hTF) z))
    (l : Path z (a • z)) (hMap : ∀ t, projection (nativeSurfaceGroup Γ hTF) (l t) = γ t) :
    nativeSurface_fundamentalGroup Γ hTF z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = a⁻¹ := by
  let S := nativeSurfaceGroup Γ hTF
  let P := projection S
  let x := P z
  let ex : P ⁻¹' {x} := ⟨z, rfl⟩
  let ey : P ⁻¹' {x} := ⟨a • z, projection_smul S a z⟩
  let cov := nativeSurface_projection_covering Γ hTF
  let p : C(ℍ, OrbitSurface S) := ⟨P, continuous_projection S⟩
  let Q := Path.Homotopic.Quotient.mk γ
  let L := Path.Homotopic.Quotient.mk l
  have hMap' : L.map p = Q.cast ex.property ey.property := by
    change (Path.Homotopic.Quotient.mk l).map p = _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    exact hMap t
  have hEnd : cov.isCoveringMap.monodromy Q ex = ey :=
    cov.isCoveringMap.monodromy_eq_of_map_eq L hMap'
  have hTransport : cov.fundamentalGroupToMulOpposite ex (FundamentalGroup.fromPath Q) = MulOpposite.op a := by
    apply cov.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
    exact (congrArg Subtype.val hEnd).symm
  exact congrArg (fun d : Γᵐᵒᵖ => d.unop⁻¹) hTransport

/-- All real linear representatives of the original projective subgroup. -/
def nativeProjectedLinearGroup (Γ : Subgroup PSL2) : Subgroup (SL(2, ℝ)) :=
  Γ.comap (QuotientGroup.mk' (Subgroup.center (SL(2, ℝ))))

def nativeProjectedLinearGroup_project (Γ : Subgroup PSL2) : nativeProjectedLinearGroup Γ →* Γ where
  toFun g := ⟨(QuotientGroup.mk g.val : PSL2), g.property⟩
  map_one' := Subtype.ext rfl
  map_mul' g h := Subtype.ext (QuotientGroup.mk_mul (Subgroup.center (SL(2, ℝ))) g.val h.val)

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X] [PreconnectedSpace X]
  [CWComplex.Finite (univ : Set X)]

/-- Prescribed physical edge lifts give a real linear homomorphism on the
true graph. Its projection is exactly the covering monodromy of the given
original graph map, including the orientation of the deck multiplication. -/
theorem exists_nativePrimalGraph_linear_transfer
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)
    (F : C(X, OrbitSurface (nativeSurfaceGroup Γ hTF)))
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (root : Vertex (X := X)) (r : Vertex (X := X) → ℍ)
    (hR : ∀ v, projection (nativeSurfaceGroup Γ hTF) (r v) = F (vertexPoint v))
    (A : Edge (X := X) → nativeProjectedLinearGroup Γ)
    (hEdge : ∀ e : Edge (X := X), ∃ l : Path (r (leftVertex e)) ((A e)⁻¹ • r (rightVertex e)),
      ∀ t, projection (nativeSurfaceGroup Γ hTF) (l t) = F (orientedEdgePath e t)) :
    let K := cwRootTransfer hhigh root A
    ∃ T : FundamentalGroup X (vertexPoint root) →* nativeProjectedLinearGroup Γ,
      (∀ e : Edge (X := X), T (cwRoutedGenerator (cwRootRoute hhigh root) e) =
        (K (rightVertex e))⁻¹ * A e * K (leftVertex e)) ∧
      (nativeProjectedLinearGroup_project Γ).comp T =
        (nativeSurface_fundamentalGroup Γ hTF (r root)).toMonoidHom.comp
          (FundamentalGroup.mapOfEq F (hR root).symm) := by
  let S := nativeSurfaceGroup Γ hTF
  let p : C(ℍ, OrbitSurface S) := ⟨projection S, continuous_projection S⟩
  let G := nativeProjectedLinearGroup Γ
  let project := nativeProjectedLinearGroup_project Γ
  let R := cwRootRoute hhigh root
  let K := cwRootTransfer hhigh root A
  obtain ⟨T, hT⟩ := exists_cwGraph_edgeTransferHom hhigh root A
  refine ⟨T, hT, ?_⟩
  apply MonoidHom.eq_of_eqOn_dense (cwRoutedGenerator_closure R hhigh)
  rintro _ ⟨e, rfl⟩
  let a := (K (rightVertex e))⁻¹ * A e * K (leftVertex e)
  have hAct (g : G) (z : ℍ) : g • z = project g • z := by
    change g.val • z = (QuotientGroup.mk g.val : PSL2) • z
    exact (mk_smul g.val z).symm
  have hInv (g : G) (z : ℍ) : p (g • z) = p z := by
    rw [hAct]
    exact projection_smul S (project g) z
  obtain ⟨l, hl⟩ := exists_cwRoutedEdgeLoop_lift p F r A hInv hEdge hhigh root (hR root) e
  have hEnd : (project a)⁻¹ • r root = a⁻¹ • r root := by rw [hAct, map_inv]
  let q := (R (leftVertex e)).trans ((orientedEdgePath e).trans (R (rightVertex e)).symm)
  let γ := (q.map F.continuous).cast (hR root) (hR root)
  let l' := l.cast rfl hEnd
  have hγ : ∀ t, projection S (l' t) = γ t := hl
  have hm := nativeSurface_monodromy_eq_inv_of_lift Γ hTF (r root) ((project a)⁻¹) γ l' hγ
  rw [inv_inv] at hm
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hT, cwRoutedGenerator_eq_path, FundamentalGroup.mapOfEq_apply,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact hm.symm

#print axioms nativeSurface_monodromy_eq_inv_of_lift
#print axioms exists_nativePrimalGraph_linear_transfer

end WP.V5.Stage1.CoherentLift
