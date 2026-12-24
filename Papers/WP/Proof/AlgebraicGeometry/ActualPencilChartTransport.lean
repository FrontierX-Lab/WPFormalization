import Papers.WP.Proof.AlgebraicGeometry.ActualPencilChartLinearEquiv

/-! Actual ring maps on both charts, with all scalar and primitive values
specified in the structure sheaves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A ι : Type} [CommRing A]
    {q : X ⟶ Spec (CommRingCat.of A)} {r : Z ⟶ Spec (CommRingCat.of A)}
    {P : Coordinates Z} {Q : Coordinates X} {d : ι → ℕ} {o : ι}

theorem ChartBasis.ring_ext {U : X.Opens} {g : Γ(X, U)} {x : ι → Γ(X, U)}
    (b : ChartBasis q g x) {T : Type} [CommRing T] (u v : Γ(X, U) →+* T)
    (hc : ∀ t : A, u (affineGroundConstants q U t) = v (affineGroundConstants q U t))
    (hg : u g = v g) (hx : ∀ i, u (x i) = v (x i)) : u = v := by
  let _ : Algebra A Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ := (v.comp (affineGroundConstants q U).hom).toAlgebra
  let a : Γ(X, U) →ₐ[A] T := ⟨u, hc⟩
  let c : Γ(X, U) →ₐ[A] T := ⟨v, fun _ => rfl⟩
  obtain ⟨l, hl⟩ := b
  exact congrArg AlgHom.toRingHom (Chart.ext l hl a c hg hx)

structure ChartTransfer (B : AffineFrame r P d o) (E : AffineFrame q Q d o) where
  u : Γ(X, Q.U) →+* Γ(Z, P.U)
  v : Γ(X, Q.V) →+* Γ(Z, P.V)
  ug : u Q.g = P.g
  vf : v Q.f = P.f
  ux : ∀ j, u (E.x j) = B.x j
  vy : ∀ j, v (E.y j) = B.y j
  cu : ∀ t : A, u (affineGroundConstants q Q.U t) = affineGroundConstants r P.U t
  cv : ∀ t : A, v (affineGroundConstants q Q.V t) = affineGroundConstants r P.V t

theorem AffineFrame.transfer [Finite ι] (B : AffineFrame r P d o) (E : AffineFrame q Q d o)
    (h : E.table = B.table) : Nonempty (ChartTransfer B E) := by
  let _ := Fintype.ofFinite ι
  let _ : Algebra A Γ(X, Q.U) := (affineGroundConstants q Q.U).hom.toAlgebra
  let _ : Algebra A Γ(X, Q.V) := (affineGroundConstants q Q.V).hom.toAlgebra
  let _ : Algebra A Γ(Z, P.U) := (affineGroundConstants r P.U).hom.toAlgebra
  let _ : Algebra A Γ(Z, P.V) := (affineGroundConstants r P.V).hom.toAlgebra
  obtain ⟨a, ha⟩ := E.basisU
  obtain ⟨b, hb⟩ := B.basisU
  obtain ⟨c, hc⟩ := E.basisV
  obtain ⟨e, he⟩ := B.basisV
  obtain ⟨u, ug, ux⟩ := Chart.compare a b ha hb E.table
    (fun i j z => d i + d j - (d z.val.1 + z.val.2)) E.unitU B.unitU
    (by intro i j; simp only [ha, Algebra.smul_def]; exact E.productsU i j)
    (by intro i j; rw [h]; simp only [hb, Algebra.smul_def]; exact B.productsU i j)
  obtain ⟨v, vf, vy⟩ := Chart.compare c e hc he E.table (fun _ _ z => z.val.2) E.unitV B.unitV
    (by intro i j; simp only [hc, Algebra.smul_def]; exact E.productsV i j)
    (by intro i j; rw [h]; simp only [he, Algebra.smul_def]; exact B.productsV i j)
  exact ⟨u.toRingEquiv.toRingHom, v.toRingEquiv.toRingHom, ug, vf, ux, vy,
    fun t => u.commutes t, fun t => v.commutes t⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
