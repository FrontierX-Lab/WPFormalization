import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreePresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularLocusFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPrescribedCartierPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalCartierPointChart
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericDedekind

/-! Separated affine parameter charts around the omitted points of a smooth curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

open WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} {V : X.Opens} {U : Fin m → X.Opens}

open WP.Geometry WP.Geometry.ModuleHomSheaf WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

open TopologicalSpace

variable {q : X ⟶ Spec (CommRingCat.of K)}

/-- An affine neighbourhood and a parameter cutting out one prescribed point.
The punctured neighbourhood is exactly the part lying in the distinguished open. -/
structure Parameter (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (x : X) where
  W : X.Opens
  affine : IsAffineOpen W
  mem : x ∈ W
  s : Spec (CommRingCat.of K) ⟶ X
  base : s ≫ q = 𝟙 _
  point : s (IsLocalRing.closedPoint K) = x
  inside : ⊤ ≤ s ⁻¹ᵁ W
  t : Γ(X, W)
  prime : Prime t
  kernel : RingHom.ker (actualMarkedOpenEvaluation s W inside) = Ideal.span {t}
  complement : X.basicOpen t = W ⊓ V
  single : ∀ y : X, y ∈ W → y ∉ V → y = x

variable [IsAlgClosed K] [IsIntegral X] [IsProper q]

omit [IsAlgClosed K] [IsProper q] in
theorem outside (hn : AtWorstNodal q) [NoetherianSpace X] (hV : (V : Set X).Nonempty) :
    ((V : Set X)ᶜ).Finite ∧ ∀ x : X, x ∉ V → IsClosed ({x} : Set X) := by
  have hg : ∀ Z (hZ : Z ∈ irreducibleComponents X), hZ.1.genericPoint ∈ V := by
    intro Z hZ
    have hu : Z = Set.univ := by simpa only [irreducibleComponents_eq_singleton,
      Set.mem_singleton_iff] using hZ
    obtain ⟨z, hz⟩ := hV
    have hp := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
    exact (hp.mem_open_set_iff V.isOpen).mpr ⟨z, hu.symm ▸ Set.mem_univ z, hz⟩
  exact ⟨actualNodalCurve_outsideGenericOpen_finite q hn V hg,
    actualNodalCurve_pointOutsideGenericOpen_closed q hn V hg⟩

set_option maxHeartbeats 940000 in
-- Apply the original Cartier chart theorem to the affine open avoiding the other omitted points.
theorem exists_parameter (hn : AtWorstNodal q) (hs : ∀ z, SmoothAt q z)
    (hV : (V : Set X).Nonempty) {x : X} (hx : x ∉ V) {O : X.Opens} (ho : x ∈ O) :
    ∃ P : Parameter q V x, P.W ≤ O := by
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let _ : IsNoetherian X := ⟨⟩
  obtain ⟨hf, hc⟩ := outside hn hV
  let D := (V : Set X)ᶜ \ {x}
  have hD : IsClosed D := by
    rw [← Set.biUnion_of_singleton D]
    exact (hf.sdiff).isClosed_biUnion fun y hy => hc y hy.1
  let J : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
  obtain ⟨U,hU,hxU,hUO⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ O ⊓ J from ⟨ho, fun h => h.2 rfl⟩)
  let _ : Nonempty ↥(Spec Γ(X, U)) := ⟨hU.isoSpec.hom ⟨x,hxU⟩⟩
  let _ := IntegralCover.open_curve_dedekind q hs (actualNodalCurve_dimensionLeOne q hn)
    hU.fromSpec
  let s := pointOfClosedPoint q x (hc x hx)
  have hxs : s (IsLocalRing.closedPoint K) = x := pointOfClosedPoint_apply _ _ _ _
  have hb : s ≫ q = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  let _ : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id _ _ hb
  obtain ⟨W,hW,a,t,hWU,_,ha,ht⟩ := actualNormalCurve_prescribed_principalRationalPoint_subopen
    q (actualNodalCurve_dimensionLeOne q hn) U hU s hb (hxs.symm ▸ hxU)
  have hi : ⊤ ≤ s ⁻¹ᵁ W := by rw [← ha]; simp
  have hxW : x ∈ W := hxs ▸ (show s (IsLocalRing.closedPoint K) ∈ W from
    hi (Opens.mem_top _))
  have hs₀ (y : X) (hy : y ∈ W) (hyV : y ∉ V) : y = x := by
    by_contra he
    exact (hUO (hWU hy)).2 ⟨hyV,he⟩
  have hr : Set.range s = {x} := Set.range_eq_singleton fun z =>
    (congrArg s (Subsingleton.elim z _)).trans hxs
  have hB : X.basicOpen t = W ⊓ V := by
    rw [actualRationalPoint_basicOpen_eq_complement hW a s ha t ht]
    apply Opens.ext
    ext y
    change y ∈ (W : Set X) ∩ (Set.range s)ᶜ ↔ y ∈ (W : Set X) ∩ V
    rw [hr]
    exact ⟨fun h => ⟨h.1, Classical.byContradiction fun e => h.2 (hs₀ y h.1 e)⟩,
      fun h => ⟨h.1, fun he => hx ((Set.mem_singleton_iff.mp he) ▸ h.2)⟩⟩
  have hker : RingHom.ker (actualMarkedOpenEvaluation s W hi) = Ideal.span {t} := by
    rw [actualMarkedOpenEvaluation_factorization s W hi a ha, ← Category.assoc,
      CommRingCat.hom_comp, RingHom.ker_comp_of_injective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).hom).1]
    exact ht
  have hne : t ≠ 0 := by
    intro e
    obtain ⟨y,hy⟩ := hV
    obtain ⟨z,_,hz,hz'⟩ := PreirreducibleSpace.isPreirreducible_univ W V W.isOpen V.isOpen
      ⟨x,trivial,hxW⟩ ⟨y,trivial,hy⟩
    rw [e, Scheme.basicOpen_zero] at hB
    exact (hB.ge (show z ∈ W ⊓ V from ⟨hz,hz'⟩) : z ∈ (⊥ : X.Opens))
  let _ : Nonempty W := ⟨x,hxW⟩
  have hp : Prime t := (Ideal.span_singleton_prime hne).mp (by
    rw [← hker]
    exact RingHom.ker_isPrime _)
  exact ⟨⟨W,hW,hxW,s,hb,hxs,hi,t,hp,hker,hB,hs₀⟩,hWU.trans (hUO.trans inf_le_left)⟩

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
