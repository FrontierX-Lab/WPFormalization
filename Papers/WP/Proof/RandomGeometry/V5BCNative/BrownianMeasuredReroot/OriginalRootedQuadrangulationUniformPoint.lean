import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRootedQuadrangulationRotation
import Mathlib.Probability.Distributions.Uniform

/-! In the literal finite rooted quadrangulation family, the vertex
choice has `n+2` possibilities for every map. The uniform pointed law
therefore has a uniform conditional vertex on that same map. -/

noncomputable section
set_option autoImplicit false

open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

private def representative {n : ℕ} (q : RootedQuadrangulation n) : RootedQuadRotation n :=
  Classical.choose (Quotient.exists_rep q)

private theorem representative_mk {n : ℕ} (q : RootedQuadrangulation n) :
    ⟦representative q⟧ = q := Classical.choose_spec (Quotient.exists_rep q)

/-- The vertices of the actual rooted isomorphism class. Its shown
representative can be changed across the unique rooted isomorphism. -/
abbrev RootedQuadVertex {n : ℕ} (q : RootedQuadrangulation n) := (representative q).Vertex

/-- Transport the actual vertex orbits from any represented rotation
system to the vertices of the same rooted quadrangulation. -/
def rootedQuadVertexEquiv {n : ℕ} (q : RootedQuadRotation n) :
    q.Vertex ≃ RootedQuadVertex (⟦q⟧ : RootedQuadrangulation n) := by
  let Q : RootedQuadrangulation n := ⟦q⟧
  let h : RootedQuadRotation.Iso q (representative Q) :=
    Classical.choice (Quotient.exact (representative_mk Q).symm)
  exact ⟨h.vertexMap,h.symm.vertexMap,h.vertexMap_leftInverse,h.vertexMap_rightInverse⟩

/-- A pointed rooted quadrangulation chooses a literal vertex orbit
of its original rooted map, including a possible coincidence with its root. -/
abbrev PointedRootedQuadrangulation (n : ℕ) := Σ q : RootedQuadrangulation n, RootedQuadVertex q

private instance (n : ℕ) : Fintype (RootedQuadrangulation n) := Fintype.ofFinite _

private instance {n : ℕ} (q : RootedQuadrangulation n) : Fintype (RootedQuadVertex q) :=
  Fintype.ofFinite _

/-- The true vertex fiber over each rooted map has the same Euler cardinality. -/
theorem rootedQuadVertex_card {n : ℕ} (q : RootedQuadrangulation n) :
    Fintype.card (RootedQuadVertex q) = n+2 := by
  rw [←Nat.card_eq_fintype_card]
  exact (representative q).euler

private instance {n : ℕ} (q : RootedQuadrangulation n) : Nonempty (RootedQuadVertex q) :=
  ⟨⟦(representative q).rootDart⟧⟩

private instance {n : ℕ} [Nonempty (RootedQuadrangulation n)] :
    Nonempty (PointedRootedQuadrangulation n) := by
  let q := Classical.choice (inferInstance : Nonempty (RootedQuadrangulation n))
  exact ⟨⟨q,⟦(representative q).rootDart⟧⟩⟩

/-- The uniform vertex of the same fixed original rooted map. -/
def originalUniformRootedQuadVertex {n : ℕ} (q : RootedQuadrangulation n) :
    PMF (RootedQuadVertex q) :=
  PMF.uniformOfFintype _

/-- Every rooted map has one point for each of its `n+2` actual vertices. -/
theorem pointedRootedQuadrangulation_card (n : ℕ) :
    Fintype.card (PointedRootedQuadrangulation n) =
      Fintype.card (RootedQuadrangulation n) * (n+2) := by
  rw [Fintype.card_sigma]
  simp only [rootedQuadVertex_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp

/-- Uniform pointing factors exactly into a uniform rooted map and its
uniform actual vertex. The equality applies also when the point is the root. -/
theorem uniformPointedRootedQuadrangulation_apply {n : ℕ} [Nonempty (RootedQuadrangulation n)]
    (q : RootedQuadrangulation n) (v : RootedQuadVertex q) :
    PMF.uniformOfFintype (PointedRootedQuadrangulation n) ⟨q,v⟩ =
      PMF.uniformOfFintype (RootedQuadrangulation n) q * originalUniformRootedQuadVertex q v := by
  simp only [originalUniformRootedQuadVertex,PMF.uniformOfFintype_apply,
    pointedRootedQuadrangulation_card,rootedQuadVertex_card,Nat.cast_mul]
  exact ENNReal.mul_inv (by simp) (by simp)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
