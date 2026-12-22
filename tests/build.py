#!/usr/bin/env python3
"""Reference pages for the linguistic test posters: /tests/semantics/, /tests/syntax/, /tests/pragmatics/.

Edit R (the references), LINK or SHEETS (which test cites what), then run, from the repo root:
    python3 tests/build.py
Titles take *italic*. Style: Unified Style Sheet for Linguistics.
"""
import html, pathlib, re, unicodedata

# key: (authors, year, title, type, rest); type a = article, c = chapter, b = book, t = thesis
R={
'jackendoff76':('Jackendoff, Ray','1976','Toward an explanatory semantic representation','a','*Linguistic Inquiry* 7(1). 89–150.'),
'vendler57':('Vendler, Zeno','1957','Verbs and times','a','*The Philosophical Review* 66(2). 143–160.'),
'kenny63':('Kenny, Anthony','1963','Action, emotion and will','b','London: Routledge & Kegan Paul.'),
'dowty79':('Dowty, David R.','1979','Word meaning and Montague Grammar','b','Dordrecht: Reidel.'),
'verkuyl72':('Verkuyl, Henk J.','1972','On the compositional nature of the aspects','b','Dordrecht: Reidel.'),
'lakoff66':('Lakoff, George','1966','Stative adjectives and verbs in English','c','In *Mathematical linguistics and automatic translation* (Report NSF-17). Cambridge, MA: Harvard Computation Laboratory.'),
'zwicky75':('Zwicky, Arnold M. & Jerrold M. Sadock','1975','Ambiguity tests and how to fail them','c','In John P. Kimball (ed.), *Syntax and semantics 4*, 1–36. New York: Academic Press.'),
'cruse86':('Cruse, D. A.','1986','Lexical semantics','b','Cambridge: Cambridge University Press.'),
'horn89':('Horn, Laurence R.','1989','A natural history of negation','b','Chicago: University of Chicago Press.'),
'kennedy07':('Kennedy, Christopher','2007','Vagueness and grammar: The semantics of relative and absolute gradable adjectives','a','*Linguistics and Philosophy* 30(1). 1–45.'),
'kennedy05':('Kennedy, Christopher & Louise McNally','2005','Scale structure, degree modification, and the semantics of gradable predicates','a','*Language* 81(2). 345–381.'),
'kamp95':('Kamp, Hans & Barbara Partee','1995','Prototype theory and compositionality','a','*Cognition* 57(2). 129–191.'),
'saebo09':('Sæbø, Kjell Johan','2009','Judgment ascriptions','a','*Linguistics and Philosophy* 32(4). 327–352.'),
'chierchia00':('Chierchia, Gennaro & Sally McConnell-Ginet','2000','Meaning and grammar: An introduction to semantics','b','2nd edn. Cambridge, MA: MIT Press.'),
'barwise81':('Barwise, Jon & Robin Cooper','1981','Generalized quantifiers and natural language','a','*Linguistics and Philosophy* 4(2). 159–219.'),
'ladusaw79':('Ladusaw, William A.','1979','Polarity sensitivity as inherent scope relations','t','Austin: University of Texas dissertation.'),
'milsark74':('Milsark, Gary L.','1974','Existential sentences in English','t','Cambridge, MA: MIT dissertation.'),
'keenan87':('Keenan, Edward L.','1987','A semantic definition of “indefinite NP”','c','In Eric J. Reuland & Alice G. B. ter Meulen (eds.), *The representation of (in)definiteness*, 286–317. Cambridge, MA: MIT Press.'),
'dowty87':('Dowty, David R.','1987','Collective predicates, distributive predicates, and *all*','c','In Fred Marshall, Ann Miller & Zheng-sheng Zhang (eds.), *Proceedings of the Third Eastern States Conference on Linguistics*, 97–115. Columbus: Ohio State University.'),
'carlson77':('Carlson, Gregory N.','1977','Reference to kinds in English','t','Amherst: University of Massachusetts dissertation.'),
'davidson67':('Davidson, Donald','1967','The logical form of action sentences','c','In Nicholas Rescher (ed.), *The logic of decision and action*, 81–95. Pittsburgh: University of Pittsburgh Press.'),
'karttunen76':('Karttunen, Lauri','1976','Discourse referents','c','In James D. McCawley (ed.), *Syntax and semantics 7: Notes from the linguistic underground*, 363–385. New York: Academic Press.'),
'reinhart83':('Reinhart, Tanya','1983','Anaphora and semantic interpretation','b','London: Croom Helm.'),
'jespersen24':('Jespersen, Otto','1924','The philosophy of grammar','b','London: Allen & Unwin.'),
'quine60':('Quine, W. V.','1960','Word and object','b','Cambridge, MA: MIT Press.'),
'quine56':('Quine, W. V.','1956','Quantifiers and propositional attitudes','a','*The Journal of Philosophy* 53(5). 177–187.'),
'montague73':('Montague, Richard','1973','The proper treatment of quantification in ordinary English','c','In Jaakko Hintikka, Julius Moravcsik & Patrick Suppes (eds.), *Approaches to natural language*, 221–242. Dordrecht: Reidel.'),
'fintel08':('von Fintel, Kai & Sabine Iatridou','2008','How to say *ought* in Foreign: The composition of weak necessity modals','c','In Jacqueline Guéron & Jacqueline Lecarme (eds.), *Time and modality*, 115–141. Dordrecht: Springer.'),
'lewis73':('Lewis, David','1973','Counterfactuals','b','Oxford: Blackwell.'),
'lahiri02':('Lahiri, Utpal','2002','Questions and answers in embedded contexts','b','Oxford: Oxford University Press.'),
'gajewski07':('Gajewski, Jon Robert','2007','Neg-raising and polarity','a','*Linguistics and Philosophy* 30(3). 289–328.'),
'theiler18':('Theiler, Nadine, Floris Roelofsen & Maria Aloni','2018','A uniform semantics for declarative and interrogative complements','a','*Journal of Semantics* 35(3). 409–466.'),
'fong25':('Fong, Suzana','2025','Introduction to syntax','b','Open textbook, version of September 2025.'),
'radford88':('Radford, Andrew','1988','Transformational grammar: A first course','b','Cambridge: Cambridge University Press.'),
'merchant04':('Merchant, Jason','2004','Fragments and ellipsis','a','*Linguistics and Philosophy* 27(6). 661–738.'),
'hankamer76':('Hankamer, Jorge & Ivan Sag','1976','Deep and surface anaphora','a','*Linguistic Inquiry* 7(3). 391–428.'),
'higgins73':('Higgins, Francis Roger','1973','The pseudo-cleft construction in English','t','Cambridge, MA: MIT dissertation.'),
'chomsky57':('Chomsky, Noam','1957','Syntactic structures','b','The Hague: Mouton.'),
'lakoffross66':('Lakoff, George & John R. Ross','1966','A criterion for verb phrase constituency','c','In *Mathematical linguistics and automatic translation* (Report NSF-17). Cambridge, MA: Harvard Computation Laboratory.'),
'baker78':('Baker, C. L.','1978','Introduction to generative-transformational syntax','b','Englewood Cliffs, NJ: Prentice-Hall.'),
'jackendoff77':('Jackendoff, Ray','1977','X-bar syntax: A study of phrase structure','b','Cambridge, MA: MIT Press.'),
'mueller23':('Müller, Stefan','2023','Grammatical theory: From transformational grammar to constraint-based approaches','b','5th edn. Berlin: Language Science Press.'),
'huddleston76':('Huddleston, Rodney','1976','Some theoretical issues in the description of the English verb','a','*Lingua* 40(4). 331–383.'),
'fraser76':('Fraser, Bruce','1976','The verb-particle combination in English','b','New York: Academic Press.'),
'wasow77':('Wasow, Thomas','1977','Transformations and the lexicon','c','In Peter W. Culicover, Thomas Wasow & Adrian Akmajian (eds.), *Formal syntax*, 327–360. New York: Academic Press.'),
'keenan76':('Keenan, Edward L.','1976','Towards a universal definition of “subject”','c','In Charles N. Li (ed.), *Subject and topic*, 303–333. New York: Academic Press.'),
'klima64':('Klima, Edward S.','1964','Negation in English','c','In Jerry A. Fodor & Jerrold J. Katz (eds.), *The structure of language*, 246–323. Englewood Cliffs, NJ: Prentice-Hall.'),
'reinhart76':('Reinhart, Tanya','1976','The syntactic domain of anaphora','t','Cambridge, MA: MIT dissertation.'),
'barss86':('Barss, Andrew & Howard Lasnik','1986','A note on anaphora and double objects','a','*Linguistic Inquiry* 17(2). 347–354.'),
'rosenbaum67':('Rosenbaum, Peter S.','1967','The grammar of English predicate complement constructions','b','Cambridge, MA: MIT Press.'),
'postal74':('Postal, Paul M.','1974','On raising: One rule of English grammar and its theoretical implications','b','Cambridge, MA: MIT Press.'),
'chomsky65':('Chomsky, Noam','1965','Aspects of the theory of syntax','b','Cambridge, MA: MIT Press.'),
'pollock89':('Pollock, Jean-Yves','1989','Verb movement, universal grammar, and the structure of IP','a','*Linguistic Inquiry* 20(3). 365–424.'),
'wasow72':('Wasow, Thomas','1972','Anaphoric relations in English','t','Cambridge, MA: MIT dissertation.'),
'chomsky73':('Chomsky, Noam','1973','Conditions on transformations','c','In Stephen R. Anderson & Paul Kiparsky (eds.), *A festschrift for Morris Halle*, 232–286. New York: Holt, Rinehart & Winston.'),
'perlmutter71':('Perlmutter, David M.','1971','Deep and surface structure constraints in syntax','b','New York: Holt, Rinehart & Winston.'),
'kastner15':('Kastner, Itamar','2015','Factivity mirrors interpretation: The selectional requirements of presuppositional verbs','a','*Lingua* 164. 156–188.'),
'ross69':('Ross, John R.','1969','Guess who?','c','In Robert I. Binnick, Alice Davison, Georgia M. Green & Jerry L. Morgan (eds.), *Papers from the Fifth Regional Meeting of the Chicago Linguistic Society*, 252–286. Chicago: Chicago Linguistic Society.'),
'simpson83':('Simpson, Jane','1983','Resultatives','c','In Lori Levin, Malka Rappaport & Annie Zaenen (eds.), *Papers in Lexical-Functional Grammar*, 143–157. Bloomington: Indiana University Linguistics Club.'),
'levin95':('Levin, Beth & Malka Rappaport Hovav','1995','Unaccusativity: At the syntax–lexical semantics interface','b','Cambridge, MA: MIT Press.'),
'perlmutter78':('Perlmutter, David M.','1978','Impersonal passives and the unaccusative hypothesis','c','In *Proceedings of the Fourth Annual Meeting of the Berkeley Linguistics Society*, 157–190. Berkeley: Berkeley Linguistics Society.'),
'burzio86':('Burzio, Luigi','1986','Italian syntax: A government-binding approach','b','Dordrecht: Reidel.'),
'manzini83':('Manzini, Maria Rita','1983','On control and control theory','a','*Linguistic Inquiry* 14(3). 421–446.'),
'ross67':('Ross, John R.','1967','Constraints on variables in syntax','t','Cambridge, MA: MIT dissertation.'),
'huang82':('Huang, C.-T. James','1982','Logical relations in Chinese and the theory of grammar','t','Cambridge, MA: MIT dissertation.'),
'mccawley98':('McCawley, James D.','1998','The syntactic phenomena of English','b','2nd edn. Chicago: University of Chicago Press.'),
'bresnan78':('Bresnan, Joan & Jane Grimshaw','1978','The syntax of free relatives in English','a','*Linguistic Inquiry* 9(3). 331–391.'),
'caponigro03':('Caponigro, Ivano','2003','Free not to ask: On the semantics of free relatives and *wh*-words cross-linguistically','t','Los Angeles: University of California dissertation.'),
'karttunen73':('Karttunen, Lauri','1973','Presuppositions of compound sentences','a','*Linguistic Inquiry* 4(2). 169–193.'),
'grice75':('Grice, H. P.','1975','Logic and conversation','c','In Peter Cole & Jerry L. Morgan (eds.), *Syntax and semantics 3: Speech acts*, 41–58. New York: Academic Press.'),
'sadock78':('Sadock, Jerrold M.','1978','On testing for conversational implicature','c','In Peter Cole (ed.), *Syntax and semantics 9: Pragmatics*, 281–297. New York: Academic Press.'),
'potts05':('Potts, Christopher','2005','The logic of conventional implicatures','b','Oxford: Oxford University Press.'),
'tonhauser12':('Tonhauser, Judith','2012','Diagnosing (not-)at-issue content','c','In *Proceedings of Semantics of Under-represented Languages of the Americas (SULA) 6*, 239–254. Amherst, MA: GLSA.'),
'shanon76':('Shanon, Benny','1976','On the two kinds of presuppositions in natural language','a','*Foundations of Language* 14(2). 247–249.'),
'fintel04':('von Fintel, Kai','2004','Would you believe it? The King of France is back! Presuppositions and truth-value intuitions','c','In Marga Reimer & Anne Bezuidenhout (eds.), *Descriptions and beyond*, 315–341. Oxford: Oxford University Press.'),
'simons01':('Simons, Mandy','2001','On the conversational basis of some presuppositions','c','In *Proceedings of Semantics and Linguistic Theory (SALT) 11*, 431–448.'),
'abusch10':('Abusch, Dorit','2010','Presupposition triggering from alternatives','a','*Journal of Semantics* 27(1). 37–80.'),
'kripke09':('Kripke, Saul A.','2009','Presupposition and anaphora: Remarks on the formulation of the projection problem','a','*Linguistic Inquiry* 40(3). 367–386.'),
'heim91':('Heim, Irene','1991','Artikel und Definitheit','c','In Arnim von Stechow & Dieter Wunderlich (eds.), *Semantik: Ein internationales Handbuch der zeitgenössischen Forschung*, 487–535. Berlin: de Gruyter.'),
'tonhauser13':('Tonhauser, Judith, David Beaver, Craige Roberts & Mandy Simons','2013','Toward a taxonomy of projective content','a','*Language* 89(1). 66–109.'),
'simons10':('Simons, Mandy, Judith Tonhauser, David Beaver & Craige Roberts','2010','What projects and why','c','In *Proceedings of Semantics and Linguistic Theory (SALT) 20*, 309–327.'),
'tonhauser18':('Tonhauser, Judith, David I. Beaver & Judith Degen','2018','How projective is projective content? Gradience in projectivity and at-issueness','a','*Journal of Semantics* 35(3). 495–542.'),
'kiparsky70':('Kiparsky, Paul & Carol Kiparsky','1970','Fact','c','In Manfred Bierwisch & Karl Erich Heidolph (eds.), *Progress in linguistics*, 143–173. The Hague: Mouton.'),
'karttunen71':('Karttunen, Lauri','1971','Some observations on factivity','a','*Papers in Linguistics* 4(1). 55–69.'),
'horn72':('Horn, Laurence R.','1972','On the semantic properties of logical operators in English','t','Los Angeles: University of California dissertation.'),
'hurford74':('Hurford, James R.','1974','Exclusive or inclusive disjunction','a','*Foundations of Language* 11(3). 409–411.'),
'horn92':('Horn, Laurence R.','1992','The said and the unsaid','c','In *Proceedings of Semantics and Linguistic Theory (SALT) 2*, 163–192.'),
'kamp73':('Kamp, Hans','1973','Free choice permission','a','*Proceedings of the Aristotelian Society* 74. 57–74.'),
'horn85':('Horn, Laurence R.','1985','Metalinguistic negation and pragmatic ambiguity','a','*Language* 61(1). 121–174.'),
'cohen71':('Cohen, L. Jonathan','1971','Some remarks on Grice’s views about the logical particles of natural language','c','In Yehoshua Bar-Hillel (ed.), *Pragmatics of natural languages*, 50–68. Dordrecht: Reidel.'),
'potts07':('Potts, Christopher','2007','The expressive dimension','a','*Theoretical Linguistics* 33(2). 165–198.'),
'grice61':('Grice, H. P.','1961','The causal theory of perception','a','*Proceedings of the Aristotelian Society, Supplementary Volume* 35. 121–152.'),
'rooth92':('Rooth, Mats','1992','A theory of focus interpretation','a','*Natural Language Semantics* 1(1). 75–116.'),
'rooth85':('Rooth, Mats','1985','Association with focus','t','Amherst: University of Massachusetts dissertation.'),
'schwarzschild99':('Schwarzschild, Roger','1999','GIVENness, AvoidF and other constraints on the placement of accent','a','*Natural Language Semantics* 7(2). 141–177.'),
'reinhart81':('Reinhart, Tanya','1981','Pragmatics and linguistics: An analysis of sentence topics','a','*Philosophica* 27(1). 53–94.'),
'ekiss98':('É. Kiss, Katalin','1998','Identificational focus versus information focus','a','*Language* 74(2). 245–273.'),
'austin62':('Austin, J. L.','1962','How to do things with words','b','Oxford: Clarendon Press.'),
'sadock74':('Sadock, Jerrold M.','1974','Toward a linguistic theory of speech acts','b','New York: Academic Press.'),
'moore42':('Moore, G. E.','1942','A reply to my critics','c','In Paul Arthur Schilpp (ed.), *The philosophy of G. E. Moore*, 535–677. Evanston, IL: Northwestern University.'),
'donnellan66':('Donnellan, Keith S.','1966','Reference and definite descriptions','a','*The Philosophical Review* 75(3). 281–304.'),
 'krifka98': ('Krifka, Manfred', '1998', 'The origins of telicity', 'c', 'In Susan Rothstein (ed.), *Events and grammar*, 197–235. Dordrecht: Kluwer.'),
 'kratzer91': ('Kratzer, Angelika', '1991', 'Modality', 'c', 'In Arnim von Stechow & Dieter Wunderlich (eds.), *Semantik: Ein internationales Handbuch der zeitgenössischen Forschung*, 639–650. Berlin: de Gruyter.'),
 'chomsky81': ('Chomsky, Noam', '1981', 'Lectures on government and binding', 'b', 'Dordrecht: Foris.'),
 'rizzi90': ('Rizzi, Luigi', '1990', 'Relativized minimality', 'b', 'Cambridge, MA: MIT Press.'),
 'stalnaker78': ('Stalnaker, Robert C.', '1978', 'Assertion', 'c', 'In Peter Cole (ed.), *Syntax and semantics 9: Pragmatics*, 315–332. New York: Academic Press.'),
 'heim83': ('Heim, Irene', '1983', 'On the projection problem for presuppositions', 'c', 'In *Proceedings of the Second West Coast Conference on Formal Linguistics*, 114–125. Stanford: Stanford Linguistics Association.'),
 'sauerland04': ('Sauerland, Uli', '2004', 'Scalar implicatures in complex sentences', 'a', '*Linguistics and Philosophy* 27(3). 367–391.'),
 'goodman16': ('Goodman, Noah D. & Michael C. Frank', '2016', 'Pragmatic language interpretation as probabilistic inference', 'a', '*Trends in Cognitive Sciences* 20(11). 818–829.'),
 'searle69': ('Searle, John R.', '1969', 'Speech acts: An essay in the philosophy of language', 'b', 'Cambridge: Cambridge University Press.'),
}

LINK={'krifka98': 'https://doi.org/10.1007/978-94-011-3969-4_9',
 'kratzer91': 'https://doi.org/10.1515/9783110126969.7.639',
 'stalnaker78': 'https://doi.org/10.1163/9789004368873_013',
 'sauerland04': 'https://doi.org/10.1023/B:LING.0000023378.71748.db',
 'goodman16': 'https://doi.org/10.1016/j.tics.2016.08.005',
 'searle69': 'https://doi.org/10.1017/CBO9781139173438',
 'abusch10': 'https://doi.org/10.1093/jos/ffp009',
 'barwise81': 'https://doi.org/10.1007/BF00350139',
 'bresnan78': 'https://web.stanford.edu/~bresnan/bresnan.grimshaw.LI.1978.pdf',
 'burzio86': 'https://doi.org/10.1007/978-94-009-4522-7',
 'cohen71': 'https://doi.org/10.1007/978-94-010-1713-8_3',
 'davidson67': 'https://doi.org/10.2307/jj.13027259.6',
 'dowty79': 'https://doi.org/10.1007/978-94-009-9473-7',
 'fintel04': 'https://doi.org/10.1093/oso/9780199270514.003.009',
 'fintel08': 'https://doi.org/10.1007/978-1-4020-8354-9_6',
 'fong25': 'https://sznfng.github.io/files/Introduction_to_syntax_textbook_September_2025.pdf',
 'gajewski07': 'https://doi.org/10.1007/s10988-007-9020-z',
 'grice61': 'https://doi.org/10.1093/aristoteliansupp/35.1.121',
 'grice75': 'https://doi.org/10.1163/9789004368811_003',
 'heim91': 'https://doi.org/10.1515/9783110126969.7.487',
 'horn85': 'https://doi.org/10.2307/413423',
 'horn92': 'https://doi.org/10.3765/salt.v2i0.3039',
 'huddleston76': 'https://doi.org/10.1016/0024-3841(76)90084-X',
 'kamp73': 'https://doi.org/10.1093/aristotelian/74.1.57',
 'kamp95': 'https://doi.org/10.1016/0010-0277(94)00659-9',
 'karttunen71': 'https://doi.org/10.1080/08351817109370248',
 'karttunen76': 'https://doi.org/10.1163/9789004368859_021',
 'kastner15': 'https://doi.org/10.1016/j.lingua.2015.06.004',
 'kennedy05': 'https://doi.org/10.1353/lan.2005.0071',
 'kennedy07': 'https://doi.org/10.1007/s10988-006-9008-0',
 'kiparsky70': 'https://doi.org/10.1515/9783111350219.143',
 'kripke09': 'https://doi.org/10.1162/ling.2009.40.3.367',
 'lahiri02': 'https://doi.org/10.1093/oso/9780198241331.001.0001',
 'merchant04': 'https://doi.org/10.1007/s10988-005-7378-3',
 'montague73': 'https://doi.org/10.1007/978-94-010-2506-5_10',
 'perlmutter78': 'https://doi.org/10.3765/bls.v4i0.2198',
 'potts05': 'https://doi.org/10.1093/acprof:oso/9780199273829.001.0001',
 'potts07': 'https://doi.org/10.1515/TL.2007.011',
 'quine56': 'https://doi.org/10.2307/2022451',
 'radford88': 'https://doi.org/10.1017/CBO9780511840425',
 'rooth92': 'https://doi.org/10.1007/BF02342617',
 'sadock78': 'https://doi.org/10.1163/9789004368873_011',
 'saebo09': 'https://doi.org/10.1007/s10988-009-9063-4',
 'simons01': 'https://doi.org/10.3765/salt.v11i0.3099',
 'simons10': 'https://doi.org/10.3765/salt.v20i0.2584',
 'simpson83': 'http://hdl.handle.net/2123/140',
 'theiler18': 'https://doi.org/10.1093/jos/ffy003',
 'tonhauser12': 'https://judith-tonhauser.github.io/files/tonhauser-SULA6.pdf',
 'tonhauser13': 'https://doi.org/10.1353/lan.2013.0001',
 'tonhauser18': 'https://doi.org/10.1093/jos/ffy007',
 'vendler57': 'https://doi.org/10.2307/2182371',
 'verkuyl72': 'https://doi.org/10.1007/978-94-017-2478-4',
 'zwicky75': 'https://doi.org/10.1163/9789004368828_002'}

# slug, title, PDF stem, [(number on the portrait poster, number on the landscape one, name, [references])]
SHEETS=[('semantics',
  'Semantic tests',
  'Semantic-Tests',
  [(1, 1, '*What happened was that …*', ['jackendoff76']),
   (2, 2, '*John is V-ing*', ['vendler57']),
   (3, 3, '*… for an hour*', ['vendler57']),
   (4, 4, '*… in an hour*', ['vendler57']),
   (5, 5, '*is V-ing ⇒ has V-ed*', ['kenny63']),
   (6, 6, '*John finished V-ing*', ['dowty79']),
   (7, 7, '*John almost V-ed*', ['dowty79']),
   (8, 8, 'Object swap', ['verkuyl72']),
   (9, 9, 'Agentive adverbs and imperatives', ['lakoff66']),
   (10, 30, 'Identity', ['zwicky75']),
   (11, 31, 'Zeugma', ['cruse86']),
   (12, 32, 'Scenarios for scope', ['horn89']),
   (13, 33, 'Borderline cases', ['kennedy07']),
   (14, 17, 'Gradability', ['kennedy05']),
   (15, 18, 'Adjective and noun', ['kamp95']),
   (16, 19, 'Endpoint modifiers', ['kennedy05']),
   (17, 20, 'Comparative to positive', ['kennedy05']),
   (18, 21, '*Find*', ['saebo09']),
   (19, 15, 'Contradiction', ['chierchia00']),
   (20, 16, '*Neither … nor*', ['horn89']),
   (21, 10, 'Monotonicity', ['barwise81']),
   (22, 11, 'Negative polarity items', ['ladusaw79']),
   (23, 12, 'Existential *there*', ['milsark74']),
   (24, 13, 'Symmetry', ['keenan87']),
   (25, 14, '*Each*', ['dowty87']),
   (26, 25, 'Codas and bare plurals', ['milsark74', 'carlson77']),
   (27, 26, 'Adverb drop', ['davidson67']),
   (28, 39, 'Discourse referents', ['karttunen76']),
   (29, 40, 'Sloppy identity', ['reinhart83']),
   (30, 22, 'Numerals and *much*', ['jespersen24']),
   (31, 23, 'Cumulative reference', ['quine60']),
   (32, 24, 'Kind predicates', ['carlson77']),
   (33, 27, 'Substitution', ['quine56']),
   (34, 28, 'Existence', ['montague73']),
   (35, 29, 'Continuations', ['quine56']),
   (36, 34, 'Modal force', ['fintel08']),
   (37, 35, 'Strengthening the antecedent', ['lewis73']),
   (38, 36, 'Selection', ['lahiri02']),
   (39, 37, 'Strict polarity items', ['gajewski07']),
   (40, 38, 'Veridicality', ['theiler18'])]),
 ('syntax',
  'Syntactic tests',
  'Syntactic-Tests',
  [(1, 1, 'Pro-forms', ['radford88']),
   (2, 2, 'Topicalisation', ['radford88']),
   (3, 3, '*It*-cleft', ['radford88']),
   (4, 4, 'Fragment answers', ['merchant04']),
   (5, 5, 'VP-ellipsis', ['hankamer76']),
   (6, 6, 'Pseudocleft', ['higgins73']),
   (7, 7, 'Coordination', ['chomsky57']),
   (8, 8, 'Disambiguation', ['fong25']),
   (9, 9, '*Do so*', ['lakoffross66']),
   (10, 10, '*One*', ['baker78']),
   (11, 11, 'Order', ['jackendoff77']),
   (12, 12, 'Iteration', ['mueller23']),
   (13, 18, 'Auxiliaries', ['huddleston76']),
   (14, 19, 'Particle shift', ['fraser76']),
   (15, 20, 'Adjectival passives', ['wasow77']),
   (16, 21, 'Tags', ['keenan76']),
   (17, 22, 'Sentence negation', ['klima64']),
   (18, 23, 'Reflexives', ['reinhart76']),
   (19, 24, 'Double objects', ['barss86']),
   (20, 25, 'Coreference', ['reinhart76']),
   (21, 33, 'Expletives', ['rosenbaum67']),
   (22, 34, 'Idiom chunks', ['postal74']),
   (23, 35, 'Embedded passive', ['chomsky65']),
   (24, 36, 'Expletive objects', ['postal74']),
   (25, 37, 'Adverb placement', ['pollock89']),
   (26, 38, 'Weak crossover', ['wasow72']),
   (27, 39, 'Superiority', ['chomsky73']),
   (28, 40, '*That*-trace', ['perlmutter71']),
   (29, 41, 'Weak islands', ['kastner15']),
   (30, 31, 'Case matching', ['ross69']),
   (31, 32, 'Pragmatic control', ['hankamer76']),
   (32, 26, 'Resultatives', ['simpson83']),
   (33, 27, 'Prenominal participles', ['levin95']),
   (34, 28, 'Auxiliary selection', ['perlmutter78']),
   (35, 29, '*Ne*-cliticisation', ['burzio86']),
   (36, 30, 'Purpose clauses', ['manzini83']),
   (37, 13, 'Complex DP', ['ross67']),
   (38, 14, 'Coordination', ['ross67']),
   (39, 15, '*Wh*-clause', ['chomsky73']),
   (40, 16, 'Subject', ['chomsky73']),
   (41, 17, 'Adjunct', ['huang82']),
   (42, 42, '*Wh- the hell*', ['mccawley98']),
   (43, 43, '*-ever*', ['bresnan78']),
   (44, 44, '*Whether*', ['caponigro03']),
   (45, 45, 'Multiple *wh*', ['bresnan78'])]),
 ('pragmatics',
  'Pragmatic tests',
  'Pragmatic-Tests',
  [(1, 1, 'Question', ['karttunen73']),
   (2, 2, 'Cancellation', ['grice75']),
   (3, 3, 'Reinforcement', ['sadock78']),
   (4, 4, 'Prior mention', ['potts05']),
   (5, 5, 'Direct denial', ['tonhauser12']),
   (6, 6, 'Family of sentences', ['chierchia00']),
   (7, 7, '*Hey, wait a minute*', ['shanon76', 'fintel04']),
   (8, 8, 'Filtering', ['karttunen73']),
   (9, 9, 'Explicit ignorance', ['simons01', 'abusch10']),
   (10, 10, 'Out of the blue', ['kripke09']),
   (11, 11, 'Maximise Presupposition', ['heim91']),
   (12, 14, 'Local effect', ['tonhauser13']),
   (13, 15, 'Question under discussion', ['simons10']),
   (14, 16, '*Certain that*', ['tonhauser18']),
   (15, 12, 'Complement under negation', ['kiparsky70']),
   (16, 13, 'First-person conditionals', ['karttunen71']),
   (17, 29, 'Nondetachability', ['grice75']),
   (18, 30, '*If not*', ['horn72']),
   (19, 31, 'Downward-entailing contexts', ['horn89']),
   (20, 32, 'Hurford disjunctions', ['hurford74']),
   (21, 33, 'Answers with numerals', ['horn92']),
   (22, 34, 'Free choice', ['kamp73']),
   (23, 35, 'Metalinguistic negation', ['horn85']),
   (24, 36, 'Embedding', ['cohen71']),
   (25, 21, 'Speaker orientation', ['potts05']),
   (26, 22, 'Repetition', ['potts07']),
   (27, 23, 'Denying a contrast', ['grice61']),
   (28, 24, 'Question and answer', ['rooth92']),
   (29, 25, '*Only*', ['rooth85']),
   (30, 26, 'Deaccenting', ['schwarzschild99']),
   (31, 27, '*What about X?*', ['reinhart81']),
   (32, 28, 'Corrections to clefts', ['ekiss98']),
   (33, 17, '*Hereby*', ['austin62']),
   (34, 18, '*Please*', ['sadock74']),
   (35, 19, 'Moore’s paradox', ['moore42']),
   (36, 20, '*Whoever he is*', ['donnellan66'])])]

# the definitions along the bottom of the landscape posters
STRIP={'pragmatics': [('Maxims', ['grice75']),
                ('Common ground', ['stalnaker78', 'heim83']),
                ('Scalar implicature', ['sauerland04']),
                ('Focus alternatives', ['rooth92']),
                ('Rational Speech Acts', ['goodman16']),
                ('Felicity conditions', ['searle69'])],
 'semantics': [('Entailment and monotonicity', ['barwise81']),
               ('Determiners', ['barwise81']),
               ('Nominal reference', ['krifka98']),
               ('Adjectives', ['kamp95']),
               ('Degrees', ['kennedy05']),
               ('Modals and conditionals', ['kratzer91', 'lewis73'])],
 'syntax': [('X-bar schema', ['jackendoff77']),
            ('C-command', ['reinhart76']),
            ('Binding principles', ['chomsky81']),
            ('Theta criterion', ['chomsky81']),
            ('Burzio’s generalisation', ['burzio86']),
            ('Relativised minimality', ['rizzi90'])]}


def inline(s):
    return re.sub(r"\*(.+?)\*", r"<em>\1</em>", html.escape(s, quote=False))


def sort_key(k):
    a, y = R[k][:2]
    a = re.sub(r"^(von |É\. )", "", a)
    return unicodedata.normalize("NFD", a).encode("ascii", "ignore").decode().lower().replace("&", ""), y


def entry(k, tests, strip):
    a, y, t, kind, rest = R[k]
    title = "<em>" + re.sub(r"\*(.+?)\*", r"</em>\1<em>", html.escape(t, quote=False)) + "</em>" if kind in "bt" else inline(t)
    title = title.replace("<em></em>", "")
    if k in LINK:
        title = f'<a href="{html.escape(LINK[k])}" target="_blank" rel="noopener">{title}</a>'
    label = "Test" if len(tests) == 1 else "Tests"

    def numbered(which):
        return "; ".join(f'<span class="n">{t[which]}</span> {inline(t[2])}' for t in sorted(tests, key=lambda t: t[which]))

    cited = ""
    if tests:
        cited += f'<p class="for"><span class="lab">{label}</span> <span class="por">{numbered(0)}</span><span class="lan">{numbered(1)}</span></p>'
    if strip:
        cited += f'<p class="for"><span class="lab">Definitions on the landscape poster</span> {"; ".join(strip)}</p>'
    dot = "" if a.endswith(".") else "."
    return (f'      <li id="{k}"><p class="ref">{html.escape(a)}{dot} {y}. {title}{"" if t.endswith("?") else "."} {inline(rest)}</p>'
            f'{cited}</li>')


CSS = """
  :root{--paper:oklch(0.986 0.004 95);--ink:oklch(0.245 0.012 260);--ink-soft:oklch(0.44 0.012 260);--rule:oklch(0.885 0.008 260);
    --rule-strong:oklch(0.8 0.01 260);--accent:oklch(0.55 0.15 33);--accent-deep:oklch(0.46 0.14 33);--accent-soft:oklch(0.95 0.03 45);
    --sans:"Space Grotesk",system-ui,sans-serif;--serif:"Newsreader",Georgia,serif;--mono:"JetBrains Mono",ui-monospace,monospace;}
  *{box-sizing:border-box;}
  body{margin:0;background:var(--paper);color:var(--ink);font-family:var(--serif);font-size:1.08rem;line-height:1.55;-webkit-font-smoothing:antialiased;}
  .wrap{max-width:820px;margin:0 auto;padding-inline:clamp(20px,5vw,48px);}
  header{border-bottom:1px solid var(--rule);}
  header .wrap{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:4px 20px;min-height:64px;padding-block:10px;}
  header a{text-decoration:none;color:var(--ink);}
  header b{font-family:var(--sans);font-weight:600;font-size:1.02rem;letter-spacing:-0.01em;}
  header .back{font-family:var(--mono);font-size:0.78rem;color:var(--ink-soft);padding:6px 0;}
  main{padding-block:clamp(36px,6vw,64px) 72px;}
  h1{font-family:var(--sans);font-weight:600;font-size:clamp(1.9rem,5vw,2.6rem);letter-spacing:-0.025em;line-height:1.1;margin:0 0 14px;}
  .lede{margin:0 0 20px;color:var(--ink-soft);}
  .acts{display:flex;flex-wrap:wrap;gap:10px;margin:0 0 28px;font-family:var(--mono);font-size:0.8rem;}
  .acts a{display:inline-block;padding:10px 15px;background:var(--ink);border:1px solid var(--ink);text-decoration:none;color:var(--paper);}
  .acts a:hover{background:var(--accent-deep);border-color:var(--accent-deep);}
  .numbering{display:flex;flex-wrap:wrap;align-items:center;gap:6px 8px;margin:0 0 14px;font-size:0.98rem;color:var(--ink-soft);}
  .numbering button{font:inherit;font-family:var(--mono);font-size:0.78rem;color:var(--ink);background:none;border:1px solid var(--rule-strong);padding:6px 11px;cursor:pointer;}
  .numbering button[aria-pressed="true"]{background:var(--accent-soft);border-color:var(--accent);color:var(--accent-deep);}
  .lan, .landscape .por{display:none;}
  .landscape .lan{display:inline;}
  .more{margin:28px 0 0;color:var(--ink-soft);}
  .more a{color:var(--accent-deep);text-underline-offset:2px;}
  ol{list-style:none;margin:0;padding:0;border-top:1px solid var(--rule);}
  li{padding:14px 0;border-bottom:1px solid var(--rule);}
  li p{margin:0;}
  .ref{padding-left:1.6em;text-indent:-1.6em;overflow-wrap:break-word;}
  .ref a{color:var(--accent-deep);text-decoration:underline;text-underline-offset:2px;text-decoration-color:var(--rule-strong);}
  .ref a:hover{text-decoration-color:var(--accent);}
  .for{padding-left:1.6em;margin-top:3px !important;font-size:0.95rem;color:var(--ink-soft);}
  .for .lab{font-family:var(--mono);font-size:0.75rem;margin-right:2px;}
  .for .n{font-weight:600;color:var(--ink);}
  :focus-visible{outline:2px solid var(--accent-deep);outline-offset:3px;}
  @media print{header,.acts,.numbering button[aria-pressed="false"],.more{display:none;}body{font-size:10.5pt;}li{break-inside:avoid;padding:6px 0;}}
"""


def page(slug, title, pdf, tests):
    by = {}
    for por, lan, name, keys in tests:
        for k in keys:
            by.setdefault(k, ([], []))[0].append((por, lan, name))
    for name, keys in STRIP[slug]:
        for k in keys:
            by.setdefault(k, ([], []))[1].append(name)
    items = "\n".join(entry(k, *by[k]) for k in sorted(by, key=sort_key))
    others = " · ".join(f'<a href="../{s}/">{t}</a>' for s, t, *_ in SHEETS if s != slug)
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}: references. Thomas Stephen</title>
<meta name="description" content="Full references for the {title.lower()} poster, with the tests each one is cited for.">
<link rel="canonical" href="https://www.tstephen.com/tests/{slug}/">
<link rel="icon" type="image/png" href="../../images/favicon.png">
<link rel="apple-touch-icon" href="../../images/apple-touch-icon.png">
<link rel="stylesheet" href="../../fonts/fonts.css">
<!-- Generated by tests/build.py: edit that file and rebuild. -->
<style>{CSS}</style>
</head>
<body>
<header><div class="wrap"><a href="../../"><b>Thomas Stephen</b></a><a class="back" href="../../#misc">← All cheat sheets</a></div></header>
<main>
  <div class="wrap">
    <h1>{title}: references</h1>
    <p class="lede">The sources cited on the poster, with the numbers of the tests each one is cited for.</p>
    <div class="acts">
      <a href="../../files/{pdf}-Portrait.pdf" target="_blank" rel="noopener">Portrait poster ↗</a>
      <a href="../../files/{pdf}-Landscape.pdf" target="_blank" rel="noopener">Landscape poster ↗</a>
    </div>
    <div class="numbering" role="group" aria-label="Test numbers">
      <span>Test numbers:</span>
      <button type="button" data-v="portrait" aria-pressed="true">portrait</button>
      <button type="button" data-v="landscape" aria-pressed="false">landscape</button>
    </div>
    <ol>
{items}
    </ol>
    <p class="more">Other posters: {others}</p>
  </div>
</main>
<script>
  // The two layouts number the tests differently; the landscape poster's QR code ends in #landscape.
  var buttons = document.querySelectorAll(".numbering button");
  function show(v) {{
    document.body.classList.toggle("landscape", v === "landscape");
    buttons.forEach(function (b) {{ b.setAttribute("aria-pressed", String(b.dataset.v === v)); }});
  }}
  function fromHash() {{ show(location.hash === "#landscape" ? "landscape" : "portrait"); }}
  buttons.forEach(function (b) {{ b.addEventListener("click", function () {{
    history.replaceState(null, "", b.dataset.v === "landscape" ? "#landscape" : location.pathname); show(b.dataset.v);
  }}); }});
  addEventListener("hashchange", fromHash); fromHash();
</script>
</body>
</html>
"""


if __name__ == "__main__":
    here = pathlib.Path(__file__).parent
    for sheet in SHEETS:
        out = here / sheet[0] / "index.html"
        out.parent.mkdir(exist_ok=True)
        out.write_text(page(*sheet))
        print("wrote", out)
