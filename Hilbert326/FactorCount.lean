module

public import Hilbert326.DiscardSet

/-! The factor-count lower bounds behind the specialization average. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial UniqueFactorizationMonoid

/-- Count distinct normalized rational irreducible factors of the primitive specialization. -/
def specializationFactors (P : Bivariate) (t : ℤ) : Finset ℚ[X] :=
  (normalizedFactors (specialize (primitiveFiber P) t)).toFinset

/-- A nonconstant rational polynomial has at least one irreducible factor. -/
theorem factorCount_pos (f : ℚ[X]) (hf : 0 < f.natDegree) :
    1 ≤ (normalizedFactors f).toFinset.card := by
  have hne : f ≠ 0 := by intro hz; simp [hz] at hf
  have hunit : ¬IsUnit f := by intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
  have hs : normalizedFactors f ≠ 0 := fun h => hunit ((normalizedFactors_eq_zero_iff hne).mp h)
  apply Finset.one_le_card.mpr
  by_contra hn
  have he : (normalizedFactors f).toFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  exact hs (Multiset.toFinset_eq_empty.mp he)

/-- A squarefree nonconstant reducible rational polynomial has at least two
*distinct* irreducible factors. Repeated powers cannot create a false count. -/
theorem factorCount_two (f : ℚ[X]) (hf : 0 < f.natDegree) (hsep : f.Separable)
    (hirr : ¬Irreducible f) : 2 ≤ (normalizedFactors f).toFinset.card := by
  have hne : f ≠ 0 := by intro hz; simp [hz] at hf
  have hnodup := normalizedFactors_nodup hsep.squarefree.isRadical
  have hc : (normalizedFactors f).toFinset.card = (normalizedFactors f).card :=
    Multiset.toFinset_card_of_nodup hnodup
  have hp := factorCount_pos f hf
  by_contra htwo
  have h1 : (normalizedFactors f).card = 1 := by omega
  obtain ⟨g, hg⟩ := Multiset.card_eq_one.mp h1
  have hmem : g ∈ normalizedFactors f := by rw [hg]; simp
  have hgirr := irreducible_of_normalized_factor g hmem
  have ha := prod_normalizedFactors hne
  rw [hg, Multiset.prod_singleton] at ha
  exact hirr (ha.irreducible hgirr)

/-- Outside the real discard set all fibers contribute at least one factor;
a failed degree-preserving fiber contributes at least two. -/
theorem specializationFactors_lower (P : Bivariate) (hi : Irreducible (genericFiber P))
    (hy : 0 < yDegree P) (t : ℤ) (ht : t ∉ discardSet P) :
    1 ≤ (specializationFactors P t).card ∧
    (¬Good P t → 2 ≤ (specializationFactors P t).card) := by
  obtain ⟨hgood, hdeg, hsep⟩ := specialize_off_discardSet P hi t ht
  have hd : 0 < (specialize (primitiveFiber P) t).natDegree := by rw [hdeg]; exact hy
  refine ⟨factorCount_pos _ hd, ?_⟩
  intro hbad
  apply factorCount_two _ hd hsep
  intro hirr
  apply hbad
  apply hgood.mpr
  exact ⟨hdeg.trans (yDegree_primitiveFiber P).symm, hirr⟩

end Hilbert326.Revised
