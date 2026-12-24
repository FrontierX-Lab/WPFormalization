import Papers.WP.Proof.RandomGeometry.SphereOneEdgeCatalogue.Orbits

/-! The global factor 1/2 comes from the TWO complementary ordered cap
presentations. Each fixed original labelled-cut stabilizer still has index1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
universe u v w z
namespace WP.V5.Stage1.SphereEdge
open Set WP.External
variable {n:ℕ}

theorem complement_twice (S:Finset (Fin n)):
    Finset.univ\(Finset.univ\S)=S:=by
  ext i
  simp

def StableCaps (n:ℕ):=
  {S:Finset (Fin n)//2≤S.card ∧2≤(Finset.univ\S).card}

instance stableCapsFintype (n:ℕ):Fintype (StableCaps n):=by
  unfold StableCaps
  infer_instance

def markedRootEquiv (i0:Fin n):
    {S:StableCaps n//i0∈S.val}≃MarkedCaps n i0 where
  toFun S:=⟨S.val.val,S.property,S.val.property⟩
  invFun A:=⟨⟨A.val,A.property.2⟩,A.property.1⟩
  left_inv S:=by cases S;rfl
  right_inv A:=by cases A;rfl

def complementaryRootEquiv (i0:Fin n):
    {S:StableCaps n//i0∉S.val}≃MarkedCaps n i0 where
  toFun S:=⟨Finset.univ\S.val.val,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,S.property⟩,
    S.val.property.2,by rw [complement_twice];exact S.val.property.1⟩
  invFun A:=⟨⟨Finset.univ\A.val,A.property.2.2,
    by rw [complement_twice];exact A.property.2.1⟩,by
      intro h
      exact (Finset.mem_sdiff.mp h).2 A.property.1⟩
  left_inv S:=by
    apply Subtype.ext
    apply Subtype.ext
    exact complement_twice S.val.val
  right_inv A:=by
    apply Subtype.ext
    exact complement_twice A.val

/-- Genuine finite two-presentation counting, with no geometry or
statistical count imposed as a premise. -/
theorem marked_cap_sum_half (i0:Fin n)(f:Finset (Fin n)→ℝ)
    (hSym:∀S:StableCaps n,f S.val=f (Finset.univ\S.val)):
    (∑S:MarkedCaps n i0,f S.val)=(1/2:ℝ)*∑S:StableCaps n,f S.val:=by
  have hp:(∑S:{S:StableCaps n//i0∈S.val},f S.val.val)=∑S:MarkedCaps n i0,f S.val:=
    Equiv.sum_comp (markedRootEquiv i0) (fun S:MarkedCaps n i0=>f S.val)
  have hn:(∑S:{S:StableCaps n//i0∉S.val},f S.val.val)=∑S:MarkedCaps n i0,f S.val:=by
    calc
      _=∑S:{S:StableCaps n//i0∉S.val},f (Finset.univ\S.val.val):=
        Finset.sum_congr rfl (fun S _=>hSym S.val)
      _=_:=Equiv.sum_comp (complementaryRootEquiv i0) (fun S:MarkedCaps n i0=>f S.val)
  have h:=Fintype.sum_subtype_add_sum_subtype (fun S:StableCaps n=>i0∈S.val) (fun S=>f S.val)
  rw [hp,hn] at h
  linarith

/-- Complementary presentations describe the WHOLE SAME physical cut,
with both formal edge sides and every original cusp label preserved. -/
def capCut_complement_isomorphism (S:Finset (Fin n)):
    (capCut S).Isomorphism (capCut (Finset.univ\S)) where
  vertexEquiv:=Equiv.swap 0 1
  flip:=fun _=>true
  genus_eq:=by intro c;rfl
  cusp_eq:=by
    intro i
    by_cases hi:i∈S <;> simp [capCut,hi]
  edge_eq:=by
    intro e j
    fin_cases j <;> simp [capCut]

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)

/-- Complete ORIGINAL sphere orbit kernel with its correct GLOBAL 1/2.
The actual WP factors and physical x are transported by cut isomorphisms;
no weak numeric-tag equality or per-orbit index2 is used. -/
theorem actual_sphere_one_edge_kernel_half (i0:Fin n)(x:Fin 1→ℝ)(hx:∀i,0≤x i):
    (∑o:T.Orbit 0 n 1,(T.coefficient o).toReal*(T.cut o).volumeProduct G x)=
      (1/2:ℝ)*∑S:StableCaps n,(capCut S.val).volumeProduct G x:=by
  have hSym(S:StableCaps n):
      (capCut S.val).volumeProduct G x=(capCut (Finset.univ\S.val)).volumeProduct G x:=
    (capCut_complement_isomorphism S.val).volumeProduct_eq G x hx
      (capCut_stable S.val S.property.1 S.property.2)
  calc
    _=∑o:T.Orbit 0 n 1,(capCut (sphereOneEdgeEquiv T i0 o).val).volumeProduct G x:=by
      apply Finset.sum_congr rfl
      intro o _ho
      rw [sphere_cut_coefficient T o]
      simp only [ENNReal.toReal_one,one_mul]
      exact sphere_cut_volumeProduct T i0 o x hx
    _=∑S:MarkedCaps n i0,(capCut S.val).volumeProduct G x:=
      Equiv.sum_comp (sphereOneEdgeEquiv T i0) (fun S:MarkedCaps n i0=>(capCut S.val).volumeProduct G x)
    _=_:=marked_cap_sum_half i0 (fun S=>(capCut S).volumeProduct G x) hSym

end WP.V5.Stage1.SphereEdge
