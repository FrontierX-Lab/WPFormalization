import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicProjectionPrincipalOpen
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilLeadingFibreTrace

/-! Simultaneous power generators over finite subschemes of the affine line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

open PencilGrad PencilGrad.Table

variable {R K ι : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} {o : ι}

open PencilGrad.Table.Carrier

theorem quotient_unit [IsAlgClosed K] {d f : K[X]} (hd : d ≠ 0)
    (h : ∀ x, d.IsRoot x → f.eval x ≠ 0) :
    IsUnit (algebraMap K[X] (K[X] ⧸ Ideal.span {d}) f) := by
  have hc : IsCoprime f d := by
    apply isCoprime_of_dvd _ _ (fun e => hd e.2)
    intro p hp hn h₁ h₂
    have hdeg : p.degree ≠ 0 := by
      intro he
      have eq := eq_C_of_degree_eq_zero he
      have hz : p.coeff 0 ≠ 0 := fun hz => hn (eq.trans (by rw [hz, map_zero]))
      exact hp (eq.symm ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hz))
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hdeg
    exact h x (hx.dvd h₂) (hx.dvd h₁)
  let q := Ideal.Quotient.mk (Ideal.span ({d} : Set K[X]))
  obtain ⟨a, b, he⟩ := hc.map q
  have hz : q d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [hz, mul_zero, add_zero] at he
  exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans he)

def atValue (x : K) := (evalRingHom x).comp (affine K)

theorem atValue_eq (x : K) :
    atValue x = MvPolynomial.eval (fun i : Bool => if i then 1 else x) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [atValue, RingHom.comp_apply, MvPolynomial.eval_C, affine, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
    exact eval_C
  intro i
  rw [atValue, RingHom.comp_apply, MvPolynomial.eval_X, affine, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
  cases i
  · exact eval_X
  exact map_one _

variable {c : Table w K} (h : Good o c)
local notation "B" => Carrier h (affine K)

def numbered {S : Type} [CommRing S] (v : MvPolynomial Bool K →+* S) :=
  (basis h v).reindex (Fintype.equivFin ι)

private theorem power_det (x : K) (u : B) (b : PowerBasis K (Carrier h (atValue x)))
    (hu : changeScalars h (affine K) (evalRingHom x) u = b.gen) :
    IsUnit (eval x ((numbered h (affine K)).det (fun i => u ^ i.val))) := by
  have hn : Fintype.card ι = b.dim := by
    have e := (Module.finrank_eq_card_basis (basis h (atValue x))).symm.trans
      (Module.finrank_eq_card_basis b.basis)
    simpa using e
  let a := b.basis.reindex (finCongr hn).symm
  change IsUnit (evalRingHom x ((numbered h (affine K)).det (fun i => u ^ i.val)))
  suffices he : evalRingHom x ((numbered h (affine K)).det (fun i => u ^ i.val)) =
      (numbered h (atValue x)).det a from he.symm ▸ (numbered h (atValue x)).isUnit_det a
  rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  change evalRingHom x ((numbered h (affine K)).repr (u ^ j.val) i) =
    (numbered h (atValue x)).repr (a j) i
  have haj : a j = b.gen ^ j.val := by
    unfold a
    rw [Basis.reindex_apply, PowerBasis.coe_basis]
    rfl
  rw [numbered, numbered, Basis.repr_reindex_apply, Basis.repr_reindex_apply, chart_coord,
    chart_coord, haj, ← hu]
  unfold atValue
  rw [← map_pow, coord_changeScalars]
  rfl

theorem exists_power_det
    (hb : ∀ x : K, Nonempty (PowerBasis K (Carrier h (atValue x))))
    {d : K[X]} (hd : d ≠ 0) :
    ∃ u : B, ∀ x, d.IsRoot x → eval x ((numbered h (affine K)).det (fun i => u ^ i.val)) ≠ 0 := by
  classical
  let b := fun x => (hb x).some
  let E := d.roots.toFinset
  let u := (coordinates h (affine K)).symm
    (fun i => Lagrange.interpolate E id (fun x => coordinates h (atValue x) (b x).gen i))
  refine ⟨u, ?_⟩
  intro x hx
  have hx' : x ∈ E := Multiset.mem_toFinset.mpr ((mem_roots hd).mpr hx)
  apply IsUnit.ne_zero
  apply power_det h x u (b x)
  apply (coordinates h (atValue x)).injective
  unfold atValue
  rw [coord_changeScalars]
  funext i
  exact Lagrange.eval_interpolate_at_node
    (fun a => coordinates h (atValue a) (b a).gen i) (Set.injOn_id _) hx'

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
