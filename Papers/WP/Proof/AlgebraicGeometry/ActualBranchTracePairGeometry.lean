import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTracePinchGeometry
/-! Simultaneous residue equations give split nodal neighbourhoods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function AlgebraicGeometry CategoryTheory WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

variable {σ : Type} [Finite σ] (i : B →ₐ[K] C)
    (v : σ → B →ₐ[K] K) (w : (σ × Bool) → C →ₐ[K] K)

theorem pair_geometry [IsNoetherianRing B] [Algebra.FiniteType K C]
    [SmoothOfRelativeDimension 1 (Spec.algebraMap K C)]
    (hi : Injective i) (hf : i.toRingHom.Finite) (hv : Injective v)
    (hw : Injective w) (he : ∀ p b, w p (i b) = v p.1 b)
    (h : ∀ c : C, (∀ z, w (z,true) c = w (z,false) c) →
      ∃ a b : B, (∀ z, v z a ≠ 0) ∧ i a * c = i b)
    (z : σ) : Nonempty (NodeNeighbourhood (Spec.algebraMap K B) (rational (v z))) := by
  classical
  let _ := Fintype.ofFinite σ
  obtain ⟨t,ht⟩ := interpolate v hv (fun y => if y = z then 1 else 0) Finset.univ
  apply pinch_geometry i (v z) (w (z,true)) (w (z,false)) hi hf (he _) (he _)
    (hw.ne (by simp))
  intro c hc
  have ht' (y : σ) : w (y,true) (i t * c) = w (y,false) (i t * c) := by
    rw [map_mul,map_mul,he,he]
    change v y t * _ = v y t * _
    by_cases e : y = z
    · subst y
      rw [hc]
    · simp only [ht y (Finset.mem_univ _),ite_eq_right e,zero_mul]
  obtain ⟨a,b,ha,hb⟩ := h _ ht'
  refine ⟨a*t,b,?_,by rw [map_mul,mul_assoc,hb]⟩
  rw [map_mul,ht z (Finset.mem_univ _),ite_eq_left rfl,mul_one]
  exact ha z

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
