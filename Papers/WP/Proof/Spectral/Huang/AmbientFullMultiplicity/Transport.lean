import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Span
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteEigenspaceDimension
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.AmbientMultiplicity
open WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Spectral.FullMultiplicity
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral.ActualDomination WP.V5.Spectral.SourceEigenfunctionRealization
open WP.V5.Stage1.CriticalMatching
open scoped UpperHalfPlane MatrixGroups
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}
  (A:AmbientRealization H) {hc:CompleteAmbient A}(S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
  (B:SourceBundle A hc)(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)

/-- The inverse SAME-cover pullback of every listed RH mode lies in the
literal closed operator eigenspace, and its forward L2 transport is the
original mode. No eigenvalue/count matching is a premise. -/
lemma exactVector_has_actual_preimage (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(ell:ℝ)(j:ExactIndex S X ell) :
    ∃x:ActualPDE.L2Space (sourceLift W g n hs X).group,
      x ∈ eigenspace (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell ∧
      sourceL2Map (A.model g n X).surface (hc g n X) (B.regularity g n hs X)
        (sourceLift W g n hs X) (B.geometry g n hs X) (B.areaCompatibility g n hs X) x=
        exactVector A S RH X ell j := by
  obtain ⟨hf,_hm,_hn,_hne⟩:=listed_source_eigenfunction_actual_section A B W S RH
    g n hs X j.val ell j.property
  refine ⟨hf.1.2.toLp _,?_,?_⟩
  · exact (Set.ext_iff.mp (ActualOperator.eigenspace_carrier_eq_pde
      (sourceLift W g n hs X).group (hGraph g n hs X) ell) _).mpr ⟨_,hf,rfl⟩
  · rw [sourceL2Map_toLp]
    apply Lp.ext
    have hleft:=MemLp.coeFn_toLp
      (sourceRepresentative_memLp (A.model g n X).surface (hc g n X)
        (B.regularity g n hs X) (sourceLift W g n hs X) (B.geometry g n hs X)
        (B.areaCompatibility g n hs X) hf.1.2)
    have hright:=exactVector_coe A S RH X ell j
    apply hleft.trans
    rw [source_actualRepresentative]
    exact hright.symm

/-- Exact image of the FULL actual eigenspace, in both complex-linear
directions. Completeness supplies the forward containment; each generator's
actual closed-domain preimage supplies the reverse containment. -/
theorem actual_eigenspace_map_eq_exact_span (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(ell:ℝ)(hpos:0 < ell)(hquarter:ell < 1/4) :
    (eigenspace (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell).map
      (sourceL2Map (A.model g n X).surface (hc g n X) (B.regularity g n hs X)
        (sourceLift W g n hs X) (B.geometry g n hs X) (B.areaCompatibility g n hs X)).toLinearMap =
      Submodule.span ℂ (range (exactVector A S RH X ell)) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact actual_eigenvector_mem_exact_span A S RH B W hGraph g n hs X ell hpos hquarter x hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨x,hx,he⟩:=exactVector_has_actual_preimage A S RH B W hGraph g n hs X ell j
    exact ⟨x,hx,he⟩

/-- A genuine complex linear equivalence, rather than one-way existence of
an eigenfunction. It retains the full actual eigenspace and all RH indices. -/
def actualEigenspaceEquiv (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(ell:ℝ)(hpos:0 < ell)(hquarter:ell < 1/4) :
    eigenspace (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell ≃ₗ[ℂ]
      Submodule.span ℂ (range (exactVector A S RH X ell)) := by
  let E:=eigenspace (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell
  let V:=Submodule.span ℂ (range (exactVector A S RH X ell))
  let M:=sourceL2Map (A.model g n X).surface (hc g n X) (B.regularity g n hs X)
    (sourceLift W g n hs X) (B.geometry g n hs X) (B.areaCompatibility g n hs X)
  let L:E→ₗ[ℂ]V:=(M.toLinearMap.comp E.subtype).codRestrict V (fun x=>
    actual_eigenvector_mem_exact_span A S RH B W hGraph g n hs X ell hpos hquarter x.val x.property)
  apply LinearEquiv.ofBijective L
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact M.injective (congrArg Subtype.val hxy)
  · intro y
    have hy:y.val ∈ E.map M.toLinearMap:=by
      rw [actual_eigenspace_map_eq_exact_span A S RH B W hGraph g n hs X ell hpos hquarter]
      exact y.property
    obtain ⟨x,hx,hxy⟩:=hy
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩

include RH
/-- Full finite multiplicity is obtained from the exact orthonormal RH
family after the actual complex-linear equivalence has been established. -/
theorem actual_eigenspace_finrank_eq_exact_count (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(ell:ℝ)(hpos:0 < ell)(hquarter:ell < 1/4) :
    Module.finrank ℂ (eigenspace
      (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell)=
      Nat.card (ExactIndex S X ell) := by
  classical
  let : Finite (ExactIndex S X ell):=exactIndex_finite A S RH X ell hquarter
  let : Fintype (ExactIndex S X ell):=Fintype.ofFinite _
  rw [(actualEigenspaceEquiv A S RH B W hGraph g n hs X ell hpos hquarter).finrank_eq]
  rw [finrank_span_eq_card (exactVector_orthonormal A S RH X ell).linearIndependent]
  exact (Nat.card_eq_fintype_card).symm

include RH

/-- Finiteness is derived from the genuine finite RH family via the proved
complex-linear equivalence, before any use of finrank for multiplicity. -/
lemma actual_eigenspace_finite (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(ell:ℝ)(hpos:0 < ell)(hquarter:ell < 1/4) :
    FiniteDimensional ℂ (eigenspace
      (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell) := by
  let : Finite (ExactIndex S X ell):=exactIndex_finite A S RH X ell hquarter
  let : FiniteDimensional ℂ (Submodule.span ℂ (range (exactVector A S RH X ell))):=
    FiniteDimensional.span_of_finite ℂ (finite_range _)
  let e:=actualEigenspaceEquiv A S RH B W hGraph g n hs X ell hpos hquarter
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- Exact full multiplicity for every positive subquarter energy on the
SAME literal closed operator, including residual modes. -/
theorem actual_multiplicity_eq_exact_count (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(ell:ℝ)(hpos:0 < ell)(hquarter:ell < 1/4) :
    PartialSpectral.multiplicity
      (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell=
      (Nat.card (ExactIndex S X ell):ENNReal) := by
  let : FiniteDimensional ℂ (eigenspace
      (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell):=
    actual_eigenspace_finite A S RH B W hGraph g n hs X ell hpos hquarter
  rw [PartialSpectral.multiplicity,extendedDimension_eq_finrank,
    actual_eigenspace_finrank_eq_exact_count A S RH B W hGraph g n hs X ell hpos hquarter]


end WP.V5.AmbientMultiplicity
