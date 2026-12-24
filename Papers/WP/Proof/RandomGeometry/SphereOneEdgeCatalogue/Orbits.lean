import Papers.WP.Proof.RandomGeometry.SphereOneEdgeCatalogue.Labels

/-! Complete ORIGINAL genus-zero one-edge orbit catalogue. Rooting is at
an original cusp label, not a positive-genus assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators ENNReal
universe u v w z
namespace WP.V5.Stage1.SphereEdge
open Set WP.External WP.RandomGeometry
variable {n:ℕ}

/-- Both actual cap components are stable and the chosen ORIGINAL label
lies in the first one. No orbit/count conclusion is contained in this type. -/
def MarkedCaps (n:ℕ)(i0:Fin n):=
  {S:Finset (Fin n)//i0∈S ∧2≤S.card ∧2≤(Finset.univ\S).card}

instance markedCapsFintype (i0:Fin n):Fintype (MarkedCaps n i0):=by
  unfold MarkedCaps
  infer_instance

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)

def orbitCaps (i0:Fin n)(o:T.Orbit 0 n 1):MarkedCaps n i0:=
  ⟨rootedLabels (T.cut o) i0,
    (mem_rootedLabels (T.cut o) i0 i0).mpr rfl,
    rootedLabels_stable (T.cut o) i0 (T.cut_connected o) (T.cut_euler o) (T.cut_stable o)⟩

theorem orbitCaps_injective (i0:Fin n):Function.Injective (orbitCaps T i0):=by
  intro o p h
  have heq:rootedLabels (T.cut o) i0=rootedLabels (T.cut p) i0:=congrArg Subtype.val h
  let qo:=sphere_cap_isomorphism (T.cut o) i0 (T.cut_connected o) (T.cut_euler o)
  have qp:(T.cut p).Isomorphism (capCut (rootedLabels (T.cut o) i0)):=by
    rw [heq]
    exact sphere_cap_isomorphism (T.cut p) i0 (T.cut_connected p) (T.cut_euler p)
  exact T.cut_classifies o p ⟨qo.trans qp.symm⟩

theorem orbitCaps_surjective (i0:Fin n):Function.Surjective (orbitCaps T i0):=by
  intro S
  obtain ⟨o,⟨I⟩⟩:=T.cut_realizes (g:=0) (capCut S.val)
    (capCut_stable S.val S.property.2.1 S.property.2.2)
    (capCut_connected S.val) (capCut_euler S.val)
  refine ⟨o,Subtype.ext ?_⟩
  ext i
  rw [show (orbitCaps T i0 o).val=rootedLabels (T.cut o) i0 from rfl,mem_rootedLabels,
    ←I.cusp_eq i,←I.cusp_eq i0,I.vertexEquiv.injective.eq_iff]
  by_cases hi:i∈S.val <;> simp [capCut,hi,S.property.1]

/-- Complete faithful catalogue of ALL original one-edge sphere cut
orbits, with both stable caps and every original cusp label retained. -/
def sphereOneEdgeEquiv (i0:Fin n):T.Orbit 0 n 1≃MarkedCaps n i0:=
  Equiv.ofBijective (orbitCaps T i0) ⟨orbitCaps_injective T i0,orbitCaps_surjective T i0⟩

theorem sphere_cut_coefficient (o:T.Orbit 0 n 1):T.coefficient o=1:=by
  unfold MulticurveTopology.coefficient
  rw [sphere_one_edge_orientation_index (T.cut o) (T.cut_connected o) (T.cut_euler o) (T.cut_stable o)]
  simp

/-- Physical volume transport on the SAME actual original one-edge cut,
not an identification inferred from numeric tags. -/
theorem sphere_cut_volumeProduct (i0:Fin n)(o:T.Orbit 0 n 1)
    (x:Fin 1→ℝ)(hx:∀i,0≤x i):
    (T.cut o).volumeProduct G x=(capCut (sphereOneEdgeEquiv T i0 o).val).volumeProduct G x:=
  (sphere_cap_isomorphism (T.cut o) i0 (T.cut_connected o) (T.cut_euler o)).volumeProduct_eq
    G x hx (T.cut_stable o)

/-- The complete original weighted orbit kernel is enumerated ONCE by
the original labelled two-cap data. No factor 1/2 is inserted here. -/
theorem actual_sphere_one_edge_kernel_sum (i0:Fin n)(x:Fin 1→ℝ)(hx:∀i,0≤x i):
    (∑o:T.Orbit 0 n 1,T.coefficient o*ENNReal.ofReal ((T.cut o).volumeProduct G x))=
    ∑S:MarkedCaps n i0,ENNReal.ofReal ((capCut S.val).volumeProduct G x):=by
  calc
    _=∑o:T.Orbit 0 n 1,ENNReal.ofReal ((capCut (sphereOneEdgeEquiv T i0 o).val).volumeProduct G x):=by
      apply Finset.sum_congr rfl
      intro o _ho
      rw [sphere_cut_coefficient T o,one_mul,sphere_cut_volumeProduct T i0 o x hx]
    _=_:=Equiv.sum_comp (sphereOneEdgeEquiv T i0)
      (fun S:MarkedCaps n i0=>ENNReal.ofReal ((capCut S.val).volumeProduct G x))

end WP.V5.Stage1.SphereEdge
