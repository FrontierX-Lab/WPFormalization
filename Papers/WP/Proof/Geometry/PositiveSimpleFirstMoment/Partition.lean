import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Catalog

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SimpleFirstMean
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Critical
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

lemma positiveSeparating_simple {X : G.Moduli g n (fun _ => 0)} {γ : H.Primitive g n X}
    (h : IsPositiveGenusSeparating T γ) : H.simple γ := by
  obtain ⟨o,ho⟩ := h
  exact T.orbit_simple o.val X (fun _ => γ) ho 0

lemma positiveSeparating_no_planarSide (hg : 1≤g)
    {X : G.Moduli g n (fun _ => 0)} {γ : H.Primitive g n X}
    (h : IsPositiveGenusSeparating T γ) : H.planarSide γ=none := by
  obtain ⟨o,ho⟩ := h
  cases hs : H.planarSide γ with
  | none => rfl
  | some S =>
    obtain ⟨U,_hside,hgen,_hcusps⟩ := (T.planarSide_iff o.val X (fun _ => γ) ho hg 0 S).mp hs
    have hsum : U.card≤∑c∈U,(T.cut o.val).genus c := by
      calc
        _ = ∑_c∈U,(1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun c _ => o.property.2 c)
    unfold MulticurveCutData.SideGenus at hgen
    omega

lemma nonseparating_not_positiveSeparating
    {X : G.Moduli g n (fun _ => 0)} {γ : H.Primitive g n X}
    (h : IsNonseparating T γ) : ¬IsPositiveGenusSeparating T γ := by
  obtain ⟨o,ho,hc⟩ := h
  rintro ⟨p,hp⟩
  have he := orbitMem_unique T o p.val X (fun _ => γ) ho hp
  have htwo := p.property.1
  rw [he] at hc
  omega

/-- Exact exhaustive classification of a SIMPLE primitive curve. In
particular, planarSide=none alone is never treated as nonseparating. -/
lemma simple_cases (hg : 1≤g) {X : G.Moduli g n (fun _ => 0)}
    {γ : H.Primitive g n X} (hs : H.simple γ) :
    IsPlanarPrimitive H γ ∨ IsNonseparating T γ ∨ IsPositiveGenusSeparating T γ := by
  by_cases hp : IsPlanarPrimitive H γ
  · exact Or.inl hp
  right
  have hn : H.planarSide γ=none := by
    cases he : H.planarSide γ with
    | none => rfl
    | some S => exact (hp ⟨S,he⟩).elim
  obtain ⟨o,ho,_hu⟩ := T.orbit_partition X (fun _ : Fin 1 => γ)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hs)
    (fun i j hij => (hij (Subsingleton.elim _ _)).elim)
  rcases primitive_one_edge_nonplanar_cases T hg o X (fun _ => γ) ho hn with hc|hc
  · exact Or.inl ⟨o,ho,hc⟩
  · exact Or.inr ⟨⟨o,hc⟩,ho⟩

/-- Literal COMPLETE finite catalog of simple primitive geodesics with a
physical length cutoff. It excludes nonsimple curves by the actual predicate. -/
def shortSimpleFamily (X : G.Moduli g n (fun _ => 0)) (L : ℝ) : Finset (H.Primitive g n X) :=
  (H.shortPrimitive X L).filter H.simple

def simpleSum {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (f : ℝ→M) : M := ∑γ∈shortSimpleFamily H X L,f (H.length γ)

/-- A disjoint finite weighted partition; the three right-hand sums are
all existing ACTUAL catalogs, with no statistical term inserted as data. -/
theorem simpleSum_eq_three {M : Type*} [AddCommMonoid M] (hg : 1≤g)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (f : ℝ→M) :
    simpleSum H X L f=
      WP.V5.Stage1.PositivePlanar.Weighted.planarSum H X L f+
      WP.V5.Stage1.NonseparatingMean.curveSum T X L f+
      WP.V5.Stage1.PositiveSeparatingMean.curveSum T X L f := by
  unfold simpleSum shortSimpleFamily WP.V5.Stage1.PositivePlanar.Weighted.planarSum
    WP.V5.Stage1.PositivePlanar.shortPlanarFamily WP.V5.Stage1.NonseparatingMean.curveSum
    WP.V5.Stage1.NonseparatingMean.shortFamily WP.V5.Stage1.PositiveSeparatingMean.curveSum
    WP.V5.Stage1.PositiveSeparatingMean.shortFamily
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  by_cases hs : H.simple γ
  · rcases simple_cases H T hg hs with hp|hn|hq
    · have hn : ¬IsNonseparating T γ := by
        intro h
        obtain ⟨S,hS⟩ := hp
        rw [IsNonseparating.no_planarSide T hg h] at hS
        cases hS
      have hq : ¬IsPositiveGenusSeparating T γ := by
        intro h
        obtain ⟨S,hS⟩ := hp
        rw [positiveSeparating_no_planarSide H T hg h] at hS
        cases hS
      simp only [hs,hp,hn,hq,ite_true,ite_false,add_zero]
    · have hp : ¬IsPlanarPrimitive H γ := by
        rintro ⟨S,hS⟩
        rw [IsNonseparating.no_planarSide T hg hn] at hS
        cases hS
      have hq := nonseparating_not_positiveSeparating H T hn
      simp only [hs,hp,hn,hq,ite_true,ite_false,zero_add,add_zero]
    · have hp : ¬IsPlanarPrimitive H γ := by
        rintro ⟨S,hS⟩
        rw [positiveSeparating_no_planarSide H T hg hq] at hS
        cases hS
      have hn : ¬IsNonseparating T γ := fun h => nonseparating_not_positiveSeparating H T h hq
      simp only [hs,hp,hn,hq,ite_true,ite_false,zero_add]
  · have hp : ¬IsPlanarPrimitive H γ := by
      rintro ⟨S,hS⟩
      exact hs (H.planar_simple γ S hS)
    have hn : ¬IsNonseparating T γ := fun h => hs (IsNonseparating.simple T h)
    have hq : ¬IsPositiveGenusSeparating T γ := fun h => hs (positiveSeparating_simple H T h)
    simp only [hs,hp,hn,hq,ite_false,add_zero]

end WP.V5.Stage1.SimpleFirstMean
