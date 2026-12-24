import Papers.WP.Proof.Local.WordLines.Parameters
import Papers.WP.Proof.Local.DeckPathBorel.WordEdges
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.WordLines
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.V5.Local.WordGraphBorel WP.V5.Local.DeckPathBorel WP.V5.Local.TupleAnnular
open WP.V5.Spectral.QuotientConjugacyProof

abbrev ActiveVertex {j : ℕ} (Gamma : SurfaceGroup) (a : Fin j → PSL2) :=
  {v : ShortWordIndex j × PSL2 // IsAxial (shortWordAt a v.1) ∧ v.2 ∈ Gamma.val.group}

def activeLine {j : ℕ} (Gamma : SurfaceGroup) (a : Fin j → PSL2)
    (v : ActiveVertex Gamma a) : Set ℍ :=
  axisSet (v.val.2*shortWordAt a v.val.1*v.val.2⁻¹)

theorem activeLine_range {j : ℕ} (Gamma : SurfaceGroup) (a : Fin j → PSL2) :
    range (activeLine Gamma a) = range (wordLineAt Gamma (shortBasedWords a)) := by
  ext L
  constructor
  · rintro ⟨v,rfl⟩
    let w : axialWords (shortBasedWords a) := ⟨shortWordAt a v.val.1,
      Finset.mem_filter.mpr ⟨(mem_shortBasedWords_iff a _).mpr ⟨v.val.1,rfl⟩,v.property.1⟩⟩
    let g : Deck Gamma := ⟨v.val.2,v.property.2⟩
    exact ⟨(w,g),(conjugate_axisSet v.val.2 (shortWordAt a v.val.1)).symm⟩
  · rintro ⟨⟨w,g⟩,rfl⟩
    obtain ⟨i,hi⟩ := (mem_shortBasedWords_iff a w.val).mp (Finset.mem_filter.mp w.property).1
    let v : ActiveVertex Gamma a := ⟨(i,g.val),hi.symm ▸ (Finset.mem_filter.mp w.property).2,g.property⟩
    refine ⟨v,?_⟩
    change axisSet (g.val*shortWordAt a i*g.val⁻¹) = _
    rw [hi]
    exact conjugate_axisSet g.val w.val

def activeSeed {j : ℕ} (Gamma : SurfaceGroup) (a : Fin j → PSL2)
    (i : ShortWordIndex j) (hi : IsAxial (shortWordAt a i)) : ActiveVertex Gamma a :=
  ⟨(i,1),hi,Gamma.val.group.one_mem⟩

def activeTarget {j : ℕ} (Gamma : SurfaceGroup) (a : Fin j → PSL2)
    (i : ShortWordIndex j) (hi : IsAxial (shortWordAt a i)) (g : Deck Gamma) : ActiveVertex Gamma a :=
  ⟨(i,g.val),hi,g.property⟩

theorem activeTarget_line {j : ℕ} (Gamma : SurfaceGroup) (a : Fin j → PSL2)
    (i : ShortWordIndex j) (hi : IsAxial (shortWordAt a i)) (g : Deck Gamma) :
    activeLine Gamma a (activeTarget Gamma a i hi g) =
      (fun z : ℍ => (g : PSL2) • z) '' activeLine Gamma a (activeSeed Gamma a i hi) := by
  simp only [activeLine,activeTarget,activeSeed,one_mul,inv_one,mul_one]
  exact conjugate_axisSet g.val (shortWordAt a i)

/-- Exact actual geometric support condition at an active original word,
now on the finite valid word/deck index parameterization. -/
theorem active_hull_eq_core_iff_paths {j : ℕ} (Gamma : SurfaceGroup)
    (l : SL2Lift (Deck Gamma)) (a : Fin j → PSL2)
    (D : WordRootFamily Gamma (shortBasedWords a)) (i : ShortWordIndex j)
    (hi : IsAxial (shortWordAt a i)) {x : ℍ} (hx : x ∈ axisSet (shortWordAt a i))
    (hInt : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty) :
    WP.External.ShortSupportingPieceGeometry.closedGeodesicHull
        (connectedComponentIn (wordGraph Gamma (shortBasedWords a)) x) = CoreCover.coreDomain Gamma.val.group ↔
      ∀ g : Deck Gamma, Relation.ReflTransGen
        (fun u v : ActiveVertex Gamma a => (activeLine Gamma a u ∩ activeLine Gamma a v).Nonempty)
        (activeSeed Gamma a i hi) (activeTarget Gamma a i hi g) := by
  have hx' : x ∈ activeLine Gamma a (activeSeed Gamma a i hi) := by
    simpa only [activeLine,activeSeed,one_mul,inv_one,mul_one] using hx
  exact word_hull_eq_core_iff_parameterChains Gamma l (shortBasedWords a) D
    (activeLine Gamma a) (activeLine_range Gamma a) (activeSeed Gamma a i hi)
    (activeTarget Gamma a i hi) (activeTarget_line Gamma a i hi) hx' hInt

end WP.V5.Local.WordLines
