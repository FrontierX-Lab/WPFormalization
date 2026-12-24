import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningDevelopedRegions

/-! Disjointness of distinct open tiles in the exact developed code. -/
noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open WP.V5.Brownian.BC.Geometry OpeningHead SideDevelopment

private def tile {c : Code} (D : DevelopingAtlas c) (v : Vertex c) : Set ℍ :=
  (fun z : ℍ => D.chart v • z) '' developedTriangleInterior

private theorem disjoint_of_opposite_side {j : Fin 3} {z : ℍ}
    (h : z ∈ developedSideExterior j) (hi : z ∈ developedSideInterior j) : False := by
  change ((sideFrame j)⁻¹ • z).re < 0 at h
  change 0 < ((sideFrame j)⁻¹ • z).re at hi
  exact (not_lt_of_ge hi.le) h

private theorem descendant_tile_disjoint {c : Code} (D : DevelopingAtlas c)
    (p : List Bool) (hp : ValidAddress c p) (q : List Bool) (hq : ValidAddress c (p ++ q))
    (hne : q ≠ []) :
    Disjoint (tile D (addressVertex c p hp)) (tile D (addressVertex c (p ++ q) hq)) := by
  cases q with
  | nil => exact (hne rfl).elim
  | cons b q =>
    apply disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨z,hz,he⟩
    change D.chart (addressVertex c (p ++ b :: q) hq) • z =
      D.chart (addressVertex c p hp) • a at he
    have h := developed_child_prefix_exterior D p hp b q hq (hz 0)
    rw [he,inv_smul_smul] at h
    exact disjoint_of_opposite_side h (ha (childSide b))

/-- The distinct physical open tiles in a finite or infinite code do not overlap. -/
theorem actual_code_triangle_interiors_disjoint {c : Code} (D : DevelopingAtlas c)
    {v w : Vertex c} (hvw : v ≠ w) :
    Disjoint ((fun z : ℍ => D.chart v • z) '' developedTriangleInterior)
      ((fun z : ℍ => D.chart w • z) '' developedTriangleInterior) := by
  classical
  have hIn : developedTriangleInterior ⊆ developedSideInterior 0 := fun _ hz => hz 0
  rcases v with ⟨p,hp⟩
  rcases w with ⟨q,hq⟩
  cases p with
  | none =>
    have h := actual_developed_terminal_region_avoids_tile D (v := rootVertex c) rfl hvw
    exact h.mono_left (Set.image_mono hIn)
  | some p =>
    cases q with
    | none =>
      have h := actual_developed_terminal_region_avoids_tile D
        (v := rootVertex c) rfl hvw.symm
      exact (h.mono_left (Set.image_mono hIn)).symm
    | some q =>
      have hpq : p ≠ q := fun he => hvw (Subtype.ext (congrArg some he))
      by_cases hp' : ∃ r, p ++ r = q
      · obtain ⟨r,rfl⟩ := hp'
        exact descendant_tile_disjoint D p hp r hq (fun he => hpq (by simp [he]))
      by_cases hq' : ∃ r, q ++ r = p
      · obtain ⟨r,rfl⟩ := hq'
        exact (descendant_tile_disjoint D q hq r hp (fun he => hpq (by simp [he]))).symm
      obtain ⟨v,b,e,s,r,hbe,rfl,rfl⟩ := branch_of_nonprefix_paths p q
        (fun r h => hp' ⟨r,h⟩) (fun r h => hq' ⟨r,h⟩)
      let hv := validAddress_of_append v (b::s) hp
      apply disjoint_left.mpr
      rintro z ⟨a,ha,haEq⟩ ⟨d,hd,hdEq⟩
      change D.chart (addressVertex c (v ++ b :: s) hp) • a = z at haEq
      change D.chart (addressVertex c (v ++ e :: r) hq) • d = z at hdEq
      have hWest := developed_child_prefix_exterior D v hv b s hp (ha 0)
      have hEast := developed_child_prefix_exterior D v hv e r hq (hd 0)
      rw [haEq] at hWest
      rw [hdEq] at hEast
      have hSides : childSide b ≠ childSide e := by cases b <;> cases e <;> simp_all [childSide]
      exact disjoint_of_opposite_side hEast (developed_exterior_inside_other_side hSides hWest)

end WP.V5.Brownian.BC.GraftDeterministic
