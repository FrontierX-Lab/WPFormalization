import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteOrderedCechComplex

/-! The ordered Čech complex of the actual pushforward computes the
same original sections on the inverse-image cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

variable {K : Type} [CommRing K] {X Y : Scheme.{0}} (f : Y ⟶ X)
  (N : TopCat.Sheaf (ModuleCat K) Y) {m : ℕ} (U : Fin m → X.Opens)

private abbrev F := (TopCat.Sheaf.pushforward (ModuleCat K) f.base).obj N
private abbrev P (i : Fin m) := f ⁻¹ᵁ U i
private abbrev C := actualFiniteOrderedCechComplex (F f N) U
private abbrev D := actualFiniteOrderedCechComplex N (P f U)
private abbrev T (n : ℕ) := {s : Fin (n + 1) → Fin m // StrictMono s}
private abbrev A {n : ℕ} (s : T (m := m) n) := ⨅ j, U (s.val j)
private abbrev B {n : ℕ} (s : T (m := m) n) := ⨅ j, P f U (s.val j)

private theorem preimage_intersection {n : ℕ} (s : T (m := m) n) :
    f ⁻¹ᵁ A U s = B f U s := by
  apply Opens.ext
  change (((Opens.map f.base).obj (A U s) : Y.Opens) : Set Y) = (B f U s : Set Y)
  rw [Opens.map_coe, Opens.coe_iInf, Opens.coe_iInf, Set.preimage_iInter]
  rfl

private def termIso {n : ℕ} (s : T (m := m) n) :
    (F f N).obj.obj (op (A U s)) ≅ N.obj.obj (op (B f U s)) :=
  N.obj.mapIso (eqToIso (preimage_intersection f U s).symm).op

private def cmp (n : ℕ) : (C f N U).X n ≅ (D f N U).X n :=
  (LinearEquiv.piCongrRight (fun s : T (m := m) n => (termIso f N U s).toLinearEquiv)).toModuleIso

private theorem termIso_restrict {n k : ℕ} (s : T (m := m) n) (t : T (m := m) k)
    (i : A U s ≤ A U t) (i' : B f U s ≤ B f U t) :
    (F f N).obj.map (homOfLE i).op ≫ (termIso f N U s).hom =
      (termIso f N U t).hom ≫ N.obj.map (homOfLE i').op := by
  let j := (Opens.map f.base).map (homOfLE i)
  let r := (eqToHom (preimage_intersection f U s).symm : B f U s ⟶ f ⁻¹ᵁ A U s)
  let w := (eqToHom (preimage_intersection f U t).symm : B f U t ⟶ f ⁻¹ᵁ A U t)
  change N.obj.map j.op ≫ N.obj.map r.op = N.obj.map w.op ≫ N.obj.map (homOfLE i').op
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg N.obj.map (Subsingleton.elim _ _)

set_option maxHeartbeats 1050000 in
-- Compare literal alternating restriction components by the same inverse images of intersections.
/-- The actual ordered Čech complex of a pushed sheaf is canonically the
ordered Čech complex of the original sheaf on the inverse-image opens. -/
def actualFiniteOrderedCechComplex_pushforwardIso :
    C f N U ≅ D f N U :=
  HomologicalComplex.Hom.isoOfComponents (cmp f N U) (by
    intro n k h
    change n + 1 = k at h
    subst k
    apply ConcreteCategory.hom_ext
    intro x
    funext s
    change ((D f N U).d n (n + 1) ((cmp f N U n).hom x)) s =
      (termIso f N U s).hom ((C f N U).d n (n + 1) x s)
    rw [actualFiniteOrderedCechComplex_d_apply, actualFiniteOrderedCechComplex_d_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (((-1 : ℤ) ^ i.val) • ·)
    let t := (⟨s.val ∘ i.succAbove, s.property.comp (Fin.strictMono_succAbove i)⟩ : T (m := m) n)
    let h₀ : A U s ≤ A U t := le_iInf fun j => iInf_le (fun l => U (s.val l)) (i.succAbove j)
    let h₁ : B f U s ≤ B f U t :=
      le_iInf fun j => iInf_le (fun l => P f U (s.val l)) (i.succAbove j)
    exact (ConcreteCategory.congr_hom (termIso_restrict f N U s t h₀ h₁) (x t)).symm)

end WP.AlgebraicGeometry.AffineH1
