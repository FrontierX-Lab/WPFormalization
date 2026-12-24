import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedWallContact

/-! Read either endpoint of the original ambient cut at any point on its exact labelled trace. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ENNReal
namespace WP.V5.Stage1.LiteralCutTransplant
open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.PantsCluster
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical.DisjointPants WP.V5.Stage1.BorderedClassics
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} {g n k r : ℕ}

open WP.V5.CompetingCuts

theorem joint_cut_contact_readout (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (t : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0)) (γ : Fin r → H.Primitive g n X)
    (ht : T.orbitMem t X γ) (i : Fin r)
    {x : (A.model g n X).surface.Point}
    (hx : x ∈ (A.model g n X).curves.trace (A.primitiveEquiv g n X (γ i)))
    (v : Fin (T.cut t).components) :
    let Q := (Cuts.cut t X γ ht).piece v
    x ∈ closure (Q.point '' intrinsicInterior Q.model) ↔
      ∃ j : Fin 2, (T.cut t).edgeVertex (i,j) = v := by
  let E := Cuts.cut t X γ ht
  intro Q
  have hn : x ∉ Q.point '' intrinsicInterior Q.model := by
    intro h
    rw [E.image_eq] at h
    exact h.choose i hx
  have he : x ∈ closure (Q.point '' intrinsicInterior Q.model) ↔
      x ∈ frontier (Q.point '' intrinsicInterior Q.model) :=
    ⟨fun h => ⟨h,fun hx' => hn (interior_subset hx')⟩,fun h => h.1⟩
  rw [he,(Cuts.region t X γ ht v).frontier_image]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    rw [E.boundary_eq] at ha
    let j := (E.halfSideEquiv v a).val
    have hij : i = j.1 := by
      by_contra hne
      have hdis := (AC.disjoint_iff g n X _ _ ((T.orbit_injective t X γ ht).ne hne)).mp
        (T.orbit_disjoint t X γ ht i j.1 hne)
      exact Set.disjoint_left.mp hdis hx ha
    exact ⟨j.2,by rw [hij]; exact (E.halfSideEquiv v a).property⟩
  · rintro ⟨j,hj⟩
    obtain ⟨a,ha⟩ := (E.halfSideEquiv v).surjective ⟨(i,j),hj⟩
    refine mem_iUnion.mpr ⟨a,?_⟩
    rw [E.boundary_eq,ha]
    exact hx

theorem two_sides_order {X : Type*} (a b : Fin 2 → X)
    (h : ∀ x, (∃ i, a i = x) ↔ ∃ i, b i = x) :
    ∃ f : Bool, ∀ i, a i = b (if f then i.rev else i) := by
  have ha (i) : a i = b 0 ∨ a i = b 1 := by
    obtain ⟨j,hj⟩ := (h (a i)).mp ⟨i,rfl⟩
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  have hb (i) : b i = a 0 ∨ b i = a 1 := by
    obtain ⟨j,hj⟩ := (h (b i)).mpr ⟨i,rfl⟩
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  by_cases he : a 0 = b 0
  · have he' : a 1 = b 1 := by
      rcases ha 1 with h₁|h₁
      · rcases hb 1 with h₂|h₂
        · exact (h₁.trans he.symm).trans h₂.symm
        · exact h₂.symm
      · exact h₁
    exact ⟨false,fun i => by fin_cases i <;> first | exact he | exact he'⟩
  · have h₀ := (ha 0).resolve_left he
    have h₁ := ((hb 0).resolve_left (Ne.symm he)).symm
    exact ⟨true,fun i => by fin_cases i <;> first | exact h₀ | exact h₁⟩

end WP.V5.Stage1.LiteralCutTransplant
