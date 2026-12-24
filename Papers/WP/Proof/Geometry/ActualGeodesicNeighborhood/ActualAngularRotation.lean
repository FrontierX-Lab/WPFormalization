import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinVertexStar
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The actual directions of the common-sheet geodesic stars determine
counterclockwise cyclic orders at their physical vertices. These assemble
into the exact original network rotation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Equiv
open scoped UpperHalfPlane MatrixGroups
universe u v

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicGaussBonnet

private theorem finRotate_sameCycle {n : ℕ} (x y : Fin n) :
    (finRotate n).SameCycle x y := by
  let : NeZero n := NeZero.of_pos x.pos
  let k : Fin n := y - x
  refine ⟨(k.val : ℤ),?_⟩
  rw [zpow_natCast,Equiv.Perm.coe_pow,←finCycle_eq_finRotate_iterate]
  change x + (y - x) = y
  abel

private def angleImageEquiv {D : Type v} [Fintype D] (angle : D → ℝ) (h : Injective angle) :
    D ≃ ↥(Finset.univ.image angle) := by
  classical
  exact Equiv.ofBijective
    (fun d => ⟨angle d, Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩⟩) (by
      constructor
      · intro d e he
        exact h (congrArg Subtype.val he)
      · rintro ⟨a, ha⟩
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨d, rfl⟩)

private def angularOrder {D : Type v} [Fintype D] (angle : D → ℝ) (h : Injective angle) :
    D ≃ Fin (Finset.univ.image angle).card := by
  classical
  exact (angleImageEquiv angle h).trans ((Finset.univ.image angle).orderIsoOfFin rfl).toEquiv.symm

private theorem angularOrder_ascending {D : Type v} [Fintype D] (angle : D → ℝ)
    (h : Injective angle) : StrictMono (angle ∘ (angularOrder angle h).symm) := by
  classical
  let E := angleImageEquiv angle h
  let Q := (Finset.univ.image angle).orderIsoOfFin rfl
  have hEq (i : Fin (Finset.univ.image angle).card) : angle ((angularOrder angle h).symm i) =
      (Q i).val := by
    change (E (E.symm (Q i))).val = (Q i).val
    rw [E.apply_symm_apply]
  intro i j hij
  change angle ((angularOrder angle h).symm i) < angle ((angularOrder angle h).symm j)
  rw [hEq,hEq]
  exact Q.strictMono hij

private def angularSuccessor {D : Type v} [Fintype D] (angle : D → ℝ) (h : Injective angle) :
    Equiv.Perm D := by
  classical
  exact (angularOrder angle h).symm.permCongr (finRotate _)

private theorem angularSuccessor_sameCycle {D : Type v} [Fintype D]
    (angle : D → ℝ) (h : Injective angle) (x y : D) :
    (angularSuccessor angle h).SameCycle x y := by
  classical
  let e := angularOrder angle h
  let S := finRotate (Finset.univ.image angle).card
  let C : Equiv.Perm (Fin (Finset.univ.image angle).card) →* Equiv.Perm D := {
    toFun := fun f => Equiv.permCongr e.symm f
    map_one' := by ext d; exact e.symm_apply_apply d
    map_mul' := by
      intro a b
      ext d
      change e.symm (a (b (e d))) = e.symm (a (e (e.symm (b (e d)))))
      rw [e.apply_symm_apply] }
  obtain ⟨n,hn⟩ := finRotate_sameCycle (e x) (e y)
  refine ⟨n,?_⟩
  change ((C S) ^ n) x = y
  rw [← map_zpow]
  change e.symm ((S ^ n) (e x)) = y
  rw [show (S ^ n) (e x) = e y from hn,e.symm_apply_apply]

variable {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u, v} X)

/-- The original darts based at one physical vertex. -/
abbrev DartAt (p : X) := {d : NetworkDart N // dartStart N d = p}

private def vertexPermutation : (∀ p : X, Equiv.Perm (DartAt N p)) →* Equiv.Perm (NetworkDart N) where
  toFun Q := ((Equiv.sigmaFiberEquiv (dartStart N)).symm.trans (Equiv.sigmaCongrRight Q)).trans
    (Equiv.sigmaFiberEquiv (dartStart N))
  map_one' := by ext d; rfl
  map_mul' := by
    intro Q V
    ext d
    let e := Equiv.sigmaFiberEquiv (dartStart N)
    change e ((Equiv.sigmaCongrRight (Q * V)) (e.symm d)) =
      e ((Equiv.sigmaCongrRight Q) (e.symm (e ((Equiv.sigmaCongrRight V) (e.symm d)))))
    rw [e.symm_apply_apply]
    rfl

/-- Sorting the actual angles in each vertex fibre and rotating once gives
one cyclic order there, preserving every original dart and its endpoint. -/
def networkAngularRotation (angle : ∀ p : X, DartAt N p → ℝ)
    (h : ∀ p, Injective (angle p)) : NetworkRotation N := by
  classical
  let Q (p : X) : Equiv.Perm (DartAt N p) := angularSuccessor (angle p) (h p)
  let S := vertexPermutation N Q
  have hPower (k : ℤ) (d : NetworkDart N) :
      (S ^ k) d = (((Q (dartStart N d)) ^ k) ⟨d,rfl⟩).val := by
    change ((vertexPermutation N Q) ^ k) d = _
    rw [← map_zpow]
    rfl
  refine ⟨S,fun d => (Q (dartStart N d) ⟨d,rfl⟩).property,?_⟩
  intro d e
  constructor
  · rintro ⟨k,hk⟩
    rw [hPower] at hk
    exact hk ▸ (((Q (dartStart N d)) ^ k) ⟨d,rfl⟩).property.symm
  · intro he
    let y : DartAt N (dartStart N d) := ⟨e,he.symm⟩
    obtain ⟨k,hk⟩ := angularSuccessor_sameCycle (angle _) (h _) ⟨d,rfl⟩ y
    exact ⟨k,(hPower k d).trans (congrArg Subtype.val hk)⟩

/-- The sorted indexing of every dart fibre strictly increases the angular
coordinate, and the exact original rotation is its successor with wrap. -/
theorem exists_sorted_angular_darts (angle : ∀ p : X, DartAt N p → ℝ)
    (h : ∀ p, Injective (angle p)) (p : X) :
    ∃ (n : ℕ) (σ : Fin n ≃ DartAt N p), StrictMono (angle p ∘ σ) ∧
      ∀ i, (networkAngularRotation N angle h).successor (σ i).val =
        (σ (finRotate _ i)).val := by
  classical
  let Q := angularOrder (angle p) (h p)
  refine ⟨_, Q.symm, angularOrder_ascending (angle p) (h p), ?_⟩
  intro i
  have hAct (d : DartAt N p) : (networkAngularRotation N angle h).successor d.val =
      (angularSuccessor (angle p) (h p) d).val := by
    obtain ⟨d, hd⟩ := d
    cases hd
    rfl
  rw [hAct]
  change (Q.symm (finRotate _ (Q (Q.symm i)))).val = (Q.symm (finRotate _ i)).val
  rw [Q.apply_symm_apply]

/-- The angular labels of the actual chosen Klein star retain the literal
upstairs graph and its projection-injective sheet. -/
def ActualVertexAngles {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (p : OrbitSurface Γ)
    (angle : DartAt N p → ℝ) : Prop :=
  ∃ (z : ℍ) (r : ℝ) (endpoint : DartAt N p → ℂ),
    OrbitSurface.projection Γ z = p ∧ 0 < r ∧
    InjOn (OrbitSurface.projection Γ) (Metric.ball z r) ∧
    (∀ d, endpoint d ≠ klein z) ∧
    klein '' ((OrbitSurface.projection Γ ⁻¹' N.support) ∩ Metric.ball z r) =
      (⋃ d, segment ℝ (klein z) (endpoint d)) ∩ (klein '' Metric.ball z r) ∧
    ∀ d, angle d = Complex.arg (endpoint d - klein z)

/-- The actual Klein directions at all physical vertices supply the angular
ordering while retaining their actual quotient sheets. -/
theorem exists_actual_angular_rotation {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N) :
    ∃ (angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ) (h : ∀ p, Injective (angle p)),
      (∀ p ∈ N.vertices, ActualVertexAngles N p (angle p)) ∧
      ∃ R : NetworkRotation N, R = networkAngularRotation N angle h := by
  classical
  have hVertex (p : OrbitSurface Γ) (d : DartAt N p) : p ∈ N.vertices := by
    rw [←d.property]
    obtain ⟨e,b⟩ := d.val
    cases b
    · exact N.start_vertex e
    · exact N.finish_vertex e
  have hAngles (p : OrbitSurface Γ) :
      ∃ a : DartAt N p → ℝ, Injective a ∧ (p ∈ N.vertices → ActualVertexAngles N p a) := by
    by_cases hp : p ∈ N.vertices
    · obtain ⟨z,hz⟩ := OrbitSurface.projection_surjective Γ p
      obtain ⟨r,hr,hπ,endpoint,hE,hI,hStar⟩ := exists_actual_vertex_klein_star N hN p hp z hz
      let a (d : DartAt N p) := Complex.arg (endpoint d - klein z)
      let dir (d : DartAt N p) := ‖endpoint d - klein z‖⁻¹ • (endpoint d - klein z)
      have hPos (d : DartAt N p) : 0 < ‖endpoint d - klein z‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hE d))
      have hNorm (d : DartAt N p) : ‖dir d‖ = 1 := by
        dsimp only [dir]
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hPos d).le),
          inv_mul_cancel₀ (hPos d).ne']
      have hArg (d : DartAt N p) : Complex.arg (dir d) = a d := by
        dsimp only [dir,a]
        rw [Algebra.smul_def]
        exact Complex.arg_real_mul _ (inv_pos.mpr (hPos d))
      have ha : Injective a := by
        intro x y he
        apply hI
        exact Complex.ext_norm_arg ((hNorm x).trans (hNorm y).symm)
          ((hArg x).trans (he.trans (hArg y).symm))
      exact ⟨a,ha,fun _ => ⟨z,r,endpoint,hz,hr,hπ,hE,hStar,fun _ => rfl⟩⟩
    · exact ⟨fun _ => 0,fun d _ _ => False.elim (hp (hVertex p d)),fun h => False.elim (hp h)⟩
  choose angle hAngle hStar using hAngles
  exact ⟨angle,hAngle,hStar,networkAngularRotation N angle hAngle,rfl⟩

end WP.V5.Stage1.GeodesicNeighborhood
