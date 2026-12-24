import Papers.WP.Proof.AlgebraicGeometry.ActualDisjointSimplePoleChart
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionComponentCount

/-! One simple pole on each irreducible component of a prestable curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

open AlgebraicGeometry.Scheme.IdealSheafData

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- A common simple parameter, with its rational evaluations and literal pole complement. -/
structure SimpleChart (q : X ⟶ Spec (CommRingCat.of K)) where
  U : X.Opens
  V : X.Opens
  t : Γ(X, U)
  ε : IrreducibleComponent X → Γ(X, U) →+* K
  affine : IsAffineOpen U
  cover : U ⊔ V = ⊤
  basic : X.basicOpen t = U ⊓ V
  ground : ∀ i a, ε i (affineGroundConstants q U a) = a
  divides : ∀ b, (∀ i, ε i b = 0) → t ∣ b
  meets : ∀ Z ∈ irreducibleComponents X, ∃ x ∈ Z, ∃ y ∈ Z, x ∈ V ∧ y ∉ V

set_option maxHeartbeats 1900000 in
-- Work on the reduced original components, with their disjoint ambient neighbourhoods.
/-- Choose all poles at once on the original prestable curve. -/
theorem simple_chart [IsAlgClosed K] [IsReduced X] {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus) :
    Nonempty (SimpleChart q) := by
  classical
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let L := {Z : Set X // Z ∈ irreducibleComponents X}
  let : Finite L := (NoetherianSpace.finite_irreducibleComponents (α := ↥X)).to_subtype
  choose U hU j t _hTop hUZ hDisj hGround hKer using fun Z : L =>
    actualNodal_componentAmbientPrincipalRationalPoint_in q F.nodal Z.property ⊤ (by trivial)
  let s (Z : L) := j Z ≫ (U Z).ι
  have hs (Z : L) : s Z ≫ q = 𝟙 _ := by simpa [s, Category.assoc] using hGround Z
  let V (Z : L) : X.Opens :=
    letI : IsClosedImmersion (s Z) := isClosedImmersion_of_comp_eq_id q (s Z) (hs Z)
    ⟨(Set.range (s Z))ᶜ, (s Z).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hPoleIn (Z : L) (z : Spec (CommRingCat.of K)) : s Z z ∈ Z.val :=
    hUZ Z (j Z z).property
  have hPoleOff (Z W : L) (hne : Z ≠ W) (z : Spec (CommRingCat.of K)) :
      s Z z ∉ W.val :=
    fun hw => Set.disjoint_left.mp
      (hDisj Z W.val W.property (fun h => hne (Subtype.ext h.symm))) (j Z z).property hw
  have hPair : _root_.Pairwise (Function.onFun Disjoint U) := by
    intro i k hik
    change Disjoint (U i) (U k)
    rw [disjoint_iff]
    apply bot_unique
    intro x hx
    exact Set.disjoint_left.mp
      (hDisj i k.val k.property (fun he => hik (Subtype.ext he.symm))) hx.1 (hUZ k hx.2)
  obtain ⟨u, ε, hu, hg, hd⟩ := disjoint_parameters q U hPair j hGround t hKer
  have hc : iSup U ⊔ iInf V = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ iSup U
    · exact Or.inl hx
    · right
      change x ∈ (↑(iInf V) : Set X)
      rw [Opens.coe_iInf V]
      apply Set.mem_iInter.mpr
      rintro i ⟨z,rfl⟩
      exact hx (Opens.mem_iSup.mpr ⟨i,(j i z).property⟩)
  have hb (i : L) : U i ⊓ X.basicOpen u = U i ⊓ iInf V := by
    let : IsClosedImmersion (s i) := isClosedImmersion_of_comp_eq_id q (s i) (hs i)
    have ht : X.basicOpen (t i) = U i ⊓ V i :=
      actualRationalPoint_basicOpen_eq_complement (hU i) (j i) (s i) rfl (t i) (hKer i)
    rw [← Scheme.basicOpen_res X u (homOfLE (le_iSup U i)).op,
      show X.presheaf.map (homOfLE (le_iSup U i)).op u = t i from hu i, ht]
    apply le_antisymm _ (inf_le_inf_left _ (iInf_le V i))
    apply le_inf inf_le_left
    apply le_iInf
    intro k
    by_cases hik : k = i
    · subst k
      exact inf_le_right
    · rintro x hx ⟨z,rfl⟩
      exact hPoleOff k i hik z (hUZ i hx.1)
  have hbasic : X.basicOpen u = iSup U ⊓ iInf V := by
    calc
      X.basicOpen u = iSup U ⊓ X.basicOpen u := (inf_eq_right.mpr (X.basicOpen_le u)).symm
      _ = _ := by simp only [iSup_inf_eq, hb]
  refine ⟨⟨iSup U, iInf V, u, ε, IsAffineOpen.iSup_of_disjoint hU hPair, hc, hbasic, hg, hd,
    ?_⟩⟩
  intro Z hZ
  let Z₀ : Closeds X := ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  let I := vanishingIdeal Z₀
  let i := I.subschemeι
  let C : L := ⟨Z, hZ⟩
  have hi : Set.range i = Z := I.range_subschemeι
  have hCi : Set.range i ∈ irreducibleComponents X := hi.symm ▸ hZ
  let : IsReduced I.subscheme := vanishingIdeal_subscheme_isReduced Z₀
  let : IsIntegral I.subscheme := actualReducedClosedComponent_isIntegral i hCi
  let : NoetherianSpace ↥I.subscheme :=
    i.isClosedEmbedding.isInducing.noetherianSpace
  have hDim := actualNodal_closedComponent_dimension_eq_one q F.nodal i hCi
  let k := IsLocalRing.closedPoint K
  obtain ⟨y, hy⟩ := (hi.symm ▸ hPoleIn C k : s C k ∈ Set.range i)
  have hOther : ∃ x : I.subscheme, x ≠ y := by
    by_contra! h
    let : Subsingleton ↥I.subscheme := ⟨fun a b => (h a).trans (h b).symm⟩
    have hzero := topologicalKrullDim_zero_of_discreteTopology ↥I.subscheme
    rw [hDim] at hzero
    norm_num at hzero
  obtain ⟨x, hx⟩ := hOther
  have hxFinite : i x ∈ iInf V := by
    change i x ∈ (↑(iInf V) : Set X)
    rw [Opens.coe_iInf V]
    apply Set.mem_iInter.mpr
    intro J
    change i x ∉ Set.range (s J)
    rintro ⟨z, hz⟩
    by_cases hJC : J = C
    · subst J
      have hzk : z = k := Subsingleton.elim _ _
      exact hx (i.isClosedEmbedding.injective
        (hz.symm.trans ((congrArg (s C) hzk).trans hy.symm)))
    · have hxC : i x ∈ Z := hi ▸ Set.mem_range_self x
      exact hPoleOff J C hJC z (show s J z ∈ Z from hz.symm ▸ hxC)
  have hyInfinite : i y ∉ iInf V := by
    intro hn
    have hm := iInf_le V C hn
    exact hm ⟨k, hy.symm⟩
  exact ⟨i x, hi ▸ Set.mem_range_self x, i y, hi ▸ Set.mem_range_self y,
    hxFinite, hyInfinite⟩

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
