import Papers.WP.Proof.Critical.ShortConfigurationDartCounts

/-! The marked cyclic rotations of a same-side return arc give one old
boundary walk and two new boundary walks, each with two literal darts. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.LeafNeighborhood

open Equiv Set WP.Critical.ShortConfiguration
open scoped Classical

/-- Label the two darts of each boundary cycle for a returning arc on a
single shore. Edges 0 and 1 subdivide the old cuff and edge 2 is the return. -/
def returningSameShoreBoundaryDarts : (Fin 3 × Bool) ≃ (Fin 3 × Bool) := by
  let f (p : Fin 3 × Bool) : Fin 3 × Bool :=
    (![fun b => if b then (1,false) else (0,false),
       fun b => if b then (2,false) else (0,true),
       fun b => if b then (2,true) else (1,true)] : Fin 3 → Bool → Fin 3 × Bool) p.1 p.2
  exact Equiv.ofBijective f (by decide)

private theorem perm_label_eq_of_sameCycle {X Y : Type*} (p : Perm X) (f : X → Y)
    (hf : ∀ x, f (p x) = f x) {x y : X} (h : p.SameCycle x y) : f x = f y := by
  have hPower (q : Perm X) (hq : ∀ x, f (q x) = f x) (n : ℕ) (x : X) :
      f ((q^n) x) = f x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,hq,ih]
  have hInv (x : X) : f (p⁻¹ x) = f x := by
    change f (p.symm x) = f x
    simpa only [Equiv.apply_symm_apply] using (hf (p.symm x)).symm
  obtain ⟨n,hn⟩ := h
  rw [←hn]
  cases n with
  | ofNat k =>
    change f x = f ((p ^ (k : ℤ)) x)
    rw [zpow_natCast,hPower p hf]
  | negSucc k =>
    change f x = f ((p ^ (-((k+1 : ℕ) : ℤ))) x)
    rw [zpow_neg,zpow_natCast,←inv_pow,hPower p⁻¹ hInv]

/-- Recover all three original boundary cycles from the literal same-shore
face step. The two new cycles have exactly one old cuff subarc each. -/
theorem actual_returning_same_shore_boundary_cycles {X : Type*} [MetricSpace X]
    (N : EmbeddedNetwork.{_,0} X) (R : NetworkRotation N) (edge : Fin 3 ≃ N.Edge)
    (hFace : ∀ a : Fin 3 × Bool,
      R.face N ((edge.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts a)) =
        (edge.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (a.1,!a.2))) :
    ∃ e : Fin 3 ≃ R.BoundaryCycle N, ∀ i,
      R.cycleDarts N (e i) =
        {(edge.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (i,false)),
         (edge.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (i,true))} := by
  classical
  let d : (Fin 3 × Bool) ≃ NetworkDart N :=
    returningSameShoreBoundaryDarts.trans (edge.prodCongr (Equiv.refl Bool))
  let p := R.face N
  have hStep (a : Fin 3 × Bool) : p (d a) = d (a.1,!a.2) := hFace a
  let label (x : NetworkDart N) := (d.symm x).1
  have hLabel (a : Fin 3 × Bool) : label (d a) = a.1 := by simp [label]
  have hLabelStep (x : NetworkDart N) : label (p x) = label x := by
    obtain ⟨a,rfl⟩ := d.surjective x
    rw [hStep,hLabel,hLabel]
  have hCycle (a b : Fin 3 × Bool) : p.SameCycle (d a) (d b) ↔ a.1 = b.1 := by
    constructor
    · intro h
      simpa only [hLabel] using perm_label_eq_of_sameCycle p label hLabelStep h
    · obtain ⟨i,u⟩ := a
      obtain ⟨j,v⟩ := b
      change i = j → p.SameCycle (d (i,u)) (d (j,v))
      rintro rfl
      by_cases h : u = v
      · subst v
        exact Equiv.Perm.SameCycle.refl _ _
      · have hn : v = !u := by cases u <;> cases v <;> simp_all
        rw [hn,←hStep (i,u)]
        exact ⟨1,by rw [zpow_one]⟩
  let c (i : Fin 3) := R.dartCycle N (d (i,false))
  have hC : Function.Bijective c := by
    refine ⟨?_,?_⟩
    · intro i j h
      exact (hCycle (i,false) (j,false)).mp (Quotient.exact h)
    · intro y
      obtain ⟨x,rfl⟩ := Quotient.exists_rep y
      obtain ⟨a,rfl⟩ := d.surjective x
      exact ⟨a.1,Quotient.sound ((hCycle (a.1,false) a).mpr rfl)⟩
  refine ⟨Equiv.ofBijective c hC,fun i => ?_⟩
  ext x
  obtain ⟨a,rfl⟩ := d.surjective x
  rw [R.mem_cycleDarts]
  change R.dartCycle N (d a) = c i ↔ d a ∈ {d (i,false), d (i,true)}
  have hLeft : R.dartCycle N (d a) = c i ↔ a.1 = i :=
    ⟨fun h => (hCycle a (i,false)).mp (Quotient.exact h),
      fun h => Quotient.sound ((hCycle a (i,false)).mpr h)⟩
  rw [hLeft]
  simp only [Finset.mem_insert,Finset.mem_singleton,d.injective.eq_iff]
  constructor
  · obtain ⟨j,b⟩ := a
    change j = i → (j,b) = (i,false) ∨ (j,b) = (i,true)
    rintro rfl
    cases b <;> simp
  · rintro (rfl | rfl) <;> rfl

end WP.V5.Stage1.LeafNeighborhood
