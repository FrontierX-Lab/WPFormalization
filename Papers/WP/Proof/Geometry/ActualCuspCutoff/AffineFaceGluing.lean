import Papers.WP.Proof.Geometry.ActualCuspCutoff.ClosedFaceLipschitz

/-! The affine functions of one resistance potential glue in the SAME
triangulation, using equality of the original barycentric coordinates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set
open scoped Classical BigOperators

namespace WP.V5.Spectral.PlanarCutoffs

/-- Literal barycentric coordinates of the original equilateral face,
in the same vertex order as the existing affine interpolation. -/
def referenceBarycentric (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1-p.2-p.1/Real.sqrt 3,p.2-p.1/Real.sqrt 3,2*p.1/Real.sqrt 3]

theorem affine_eq_sum_barycentric (f : Fin 3 → ℝ) (p : ℝ × ℝ) :
    affineTriangleCutoff (f 0) (f 1) (f 2) p = ∑ j, referenceBarycentric p j*f j := by
  rw [Fin.sum_univ_three]
  simp [affineTriangleCutoff,referenceBarycentric]
  ring

/-- The barycentric weight of an actual GLOBAL vertex; zero padding
makes the agreement of ordinary affine face coordinates explicit. -/
def faceVertexWeight {V : Type*} (verts : Fin 3 → V) (p : ℝ × ℝ) (v : V) : ℝ :=
  ∑ j : Fin 3, if verts j = v then referenceBarycentric p j else 0

private theorem affine_eq_sum_global_weights {V : Type*} [Fintype V]
    (verts : Fin 3 → V) (f : V → ℝ) (p : ℝ × ℝ) :
    affineTriangleCutoff (f (verts 0)) (f (verts 1)) (f (verts 2)) p =
      ∑ v : V, faceVertexWeight verts p v*f v := by
  calc
    _ = ∑ j : Fin 3, referenceBarycentric p j*f (verts j) :=
      affine_eq_sum_barycentric (f ∘ verts) p
    _ = ∑ j : Fin 3, ∑ v : V, (if verts j=v then referenceBarycentric p j else 0)*f v := by
      apply Finset.sum_congr rfl
      intro j _
      symm
      rw [Finset.sum_eq_single (verts j)]
      · simp
      · intro v _ hv
        simp [Ne.symm hv]
      · simp
    _ = _ := by simp only [faceVertexWeight,Finset.sum_mul]; rw [Finset.sum_comm]

/-- Squared Euclidean norm of the actual affine gradient; independent
of the evaluation point because the source interpolant is affine. -/
def affineTriangleSlopeSq (a b c : ℝ) : ℝ :=
  ((2*c-b-a)/Real.sqrt 3)^2+(b-a)^2

theorem affineTriangleSlopeSq_nonneg (a b c : ℝ) : 0 ≤ affineTriangleSlopeSq a b c := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The reference affine function has its true Euclidean Lipschitz
bound (not the maximum-coordinate norm of the product type). -/
theorem affine_triangle_euclidean_lipschitz (a b c : ℝ) (p q : ℝ × ℝ) :
    |affineTriangleCutoff a b c p-affineTriangleCutoff a b c q| ≤
      Real.sqrt (affineTriangleSlopeSq a b c)*‖Complex.equivRealProdCLM.symm (p-q)‖ := by
  let A := (2*c-b-a)/Real.sqrt 3
  let B := b-a
  have hEq : affineTriangleCutoff a b c p-affineTriangleCutoff a b c q =
      A*(p.1-q.1)+B*(p.2-q.2) := by simp only [affineTriangleCutoff,A,B]; ring
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [hEq,sq_abs,mul_pow,Real.sq_sqrt (affineTriangleSlopeSq_nonneg _ _ _),
    Complex.sq_norm,Complex.normSq_apply]
  change (A*(p.1-q.1)+B*(p.2-q.2))^2 ≤
    (A^2+B^2)*((p.1-q.1)*(p.1-q.1)+(p.2-q.2)*(p.2-q.2))
  nlinarith only [sq_nonneg (A*(p.2-q.2)-B*(p.1-q.1))]

/-- The same geometric face charts furnish one global interpolation;
the individual Lipschitz constants still depend on the original local
energy and only one common geometric distortion. -/
theorem exists_glued_affine_face_interpolant {X I V : Type*} [PseudoMetricSpace X] [Fintype I] [Fintype V]
    (e : I → referenceTriangle → X) (verts : I → Fin 3 → V) (f : V → ℝ)
    (hCover : (⋃ i, range (e i)) = univ)
    (hBary : ∀ i j p q, e i p = e j q → ∀ v,
      faceVertexWeight (verts i) p.val v = faceVertexWeight (verts j) q.val v)
    (A : NNReal) (hInv : ∀ i (p q : referenceTriangle),
      ‖Complex.equivRealProdCLM.symm (p.val-q.val)‖ ≤ (A:ℝ)*dist (e i p) (e i q)) :
    ∃ F : X → ℝ, (∀ i p, F (e i p) =
      affineTriangleCutoff (f (verts i 0)) (f (verts i 1)) (f (verts i 2)) p.val) ∧
    ∀ i, LipschitzOnWith (A*(Real.sqrt (affineTriangleSlopeSq
      (f (verts i 0)) (f (verts i 1)) (f (verts i 2)))).toNNReal) F (range (e i)) := by
  have hPre (x : X) : ∃ (i : I) (p : referenceTriangle), e i p = x := by
    have hx : x ∈ ⋃ i, range (e i) := by rw [hCover]; exact mem_univ _
    obtain ⟨i,p,hp⟩ := mem_iUnion.mp hx
    exact ⟨i,p,hp⟩
  choose ti tp ht using hPre
  let Φ (i : I) (p : referenceTriangle) :=
    affineTriangleCutoff (f (verts i 0)) (f (verts i 1)) (f (verts i 2)) p.val
  let F (x : X) := Φ (ti x) (tp x)
  have hF (i : I) (p : referenceTriangle) : F (e i p)=Φ i p := by
    let x := e i p
    have h := hBary (ti x) i (tp x) p (ht x)
    change Φ (ti x) (tp x) = Φ i p
    simp only [Φ,affine_eq_sum_global_weights,h]
  refine ⟨F,hF,?_⟩
  intro i
  let r := Real.sqrt (affineTriangleSlopeSq (f (verts i 0)) (f (verts i 1)) (f (verts i 2)))
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
  rw [Real.dist_eq,hF,hF]
  calc
    _ ≤ r*‖Complex.equivRealProdCLM.symm (p.val-q.val)‖ := affine_triangle_euclidean_lipschitz _ _ _ _ _
    _ ≤ r*((A:ℝ)*dist (e i p) (e i q)) := mul_le_mul_of_nonneg_left (hInv i p q) (Real.sqrt_nonneg _)
    _ = _ := by
      change _ = ((A*r.toNNReal : NNReal) : ℝ)*dist (e i p) (e i q)
      rw [NNReal.coe_mul,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      ring

end WP.V5.Spectral.PlanarCutoffs
