import os
from math import gcd, isqrt, prod

# Prime factors of up to 128 integers below 2^62.
# Strategy: batch small-factor extraction with primorial gcds (one big
# remainder modulo the product of all inputs, then a gcd per input),
# deterministic Miller-Rabin (size-tiered base sets, Sinclair's seven
# bases below 2^64), perfect square/cube checks, then Pollard-Brent
# run in batches of up to six composites at once modulo their product,
# so one big-integer step advances every sequence in the batch.

_SMALL_PRIMES = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997)
# Product of the primes below 1000, and of the primes in [1000, 50000),
# as hex; decoded once at start.
_M1000 = int.from_bytes(bytes.fromhex("0be0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696"), "big")
_CHUNK = int.from_bytes(bytes.fromhex("017afdcf820008edca2e3829943463e5e747f2b22cbcb1477f57c0247cddac5496cd3a1a9d396288de0f34e1bfda4ac94ec56d5dc3780d46bfae6890b094b0fdca11b94b9ff2b64863bef61cd58b3ae12205ba7af7dde6e14d8957912b2f90ea263c7db8c6d5657b202da754fb76b27c2bf35d6d938af76c6c2d1c9aabf8b1075ad88719e285913470b62cd7cc116a1cc36eddd16f87709b2186e34142f16ee98e27eef6d0ad2ef0bc4e4613fe9547e4284046c4b9d1cc2f9dd5f21072f0f76edadd4e627b8dd7e481ae8fd856004f50d4beb3e03d0cf1686438b4255b446810349cc4a3294ff8c385072a11ef1ce06aba292eb4dab8eebea01763cbe2e5c2270c9db9bf5cc12482ce5b05ac7a462fbfabc89967fe57d4de49cdfd7edf2e958c94f2190c26bebd550cf93fd0cb83c98eda6cf0c4f73c88df3a73c08604f68e4d09456eb6f5a4cffb35c279536b0b0ec0f1bbe1e1d2db92efa4b86b6c9e1cd414b67f8c18394d105f744bbb9bf5ecbcf30738dba496c068e14fa2d14a4c85029b09c6f1501eefd1029067592f5ece16c06b27df109bc988cf47e9ab37c734f630ed75d12ea1760687a8ef8db2102335a4bd686486516cee90c5f7ca659b37f2b372e7520463324bed9eb4508f059b3ed575ab8c2f7027b91bd65c33cbd2d7517feaa32189d39b6cd7a48d0857324536a2916b381b4b3148877365182f057aaf39fae392c8474f5717264a35325f83649c6df50e3c8d30732a73ea51279bd8aca257f7e247b89ae67fa5ff0e67255cab8ecb0790369ba6ffac81d5154801a23cc4c00880f6b1818626009493187e73932a3a885cb407340afead9c0055c6970d46353beed0880bc60f4135e7bffda366eecba8531350159c01e294ab5e0d4f126f0b135d488b733f30af805adaaa5a9a7b20f9d9f20e86ac65e22fc22411824d41c7858848b8c610c9a9605231698f7ca39f37b88af90d1be8144fe3075ac6b754a4a9332c0e6157d0024e0652c435dc194ea47e46a3a958a57bd50625454ad8e71cb0f3631a92731d421ab1b8874d7b89ebf243c13956d08171fe0f71b738ea56086c4a134ca435880223df20b13c89cb24e26fcc16cf5e118a67f4466d67879e684937dac7af562ba7ac9fd4f9c71b3da78a9b212a03a50602c98e43679d5b7fb2cff54d49c07cabfabc93e9aaddde64c44de1f8e1a49b6ce906bec7be6dbde637550164a035d357aa83125ee062e02a64e8e30d349933760fb259c0e04ba36a18edddeb43c3f8fe440b3d03c93495015a62c0a25f9cecb66ea14a88d59b6c528b3469f995cce009d0d502dfe69cafa9a0803b340b9ea8c03d95d09274e2a904aad44273e115670acc45577dd40cbd0e03a6f798a3726e95f8e839eccd2d1c34a37b3425fa366bfaf12f146f67db3b0b53d943cd5ce32938eb9fedfdfdf5860ed9fd1034c6b1fab9b3c1c353d53d3c0137700bb0d76b96707a0aea0a633462feb3685c710d0c32b4885230e855ed4da239ad75138c879005d92f06993d7c1c0e9eda77439a29e9e2e089ff25e2a3df8a65463a903d048695d8e302452bf97ef78506395993c2a1ed25eebaad23cecd263e421bcfa1a165fc4baf15717051b126166557385b1cf5bb07f00062408859358b493dfe51bb691786ed31d177c343bd6da9abb24bf19d0d5d87abfcd89050631fe08a9bc89446ef18163cf31d8939f19bcbe10878e78e393733ce9608aacc50a0a50047214dbce1b9de5a9e53dd6760b6c5ed4148c1cd7bb807c350b2001971a96b0291415aaee9fd551371e52382d0802fa0e0b47c4ce752d10d866a82972d2661c62d38fa6b496d133366fc43d393c2325d0ab7535df1a9f591bbd366bd3733c6664a3e8567a34ba2d04e34b299463f8430988a58f6e293b773c83df169cfed1b62e4b97171ede2f9a0a125c1578cc5c0a1ac024656a4149899007f61be43d0addc6b452a95241661d8e38fb5b5422d0701823b72409e3cc08b13f496cbe494a5ee34ea410dbc1022120c29d5b410403b885e76a3775700cdcaec1d9b194a4a6f114f536e502b147bedd0efe02cf95bb3ce71892c50295bf6898d8a33c70b536aa58e2895c5fb927079012f2d423b8af65a40fd5333e860ab2a89e9937719572d00000a7b0c413d046d8a9cea0dcf57a50fd43f8055eebac6d1da9f0b8364320185b9bb9767ec62329354efc7a040b17c615d5951ed8ac947f259f4ac86f6410b32bd8d4c2f2e2c7cd1d7ba0432770d3618d3a9cd76af18c57d7cc3e901d685698068f67dbe80dfc6b8ad565052638fa854bdbada9ee33cd4657955d03e57db9570119eb988538e4d605dfaa0243668ecaf98c2f16f4145dcaa7102e880e604de934e8497686e5cffb17c80793e1e2d10f2a7c28b9e51070ca44b55f333736a31ee4ef4390374f69770988c364ce577d524c19086c32b245cbec5d3e7e6dda4c854e1b9441c4539c85fb657d1eedab5f1d3870340084cd60bfdc9122cba71a87d11a88ebee0a02c3fb0da1d0fdb6a507df7df62b73b85f9344d7394ce536025d39ef210fb7d264053db7b0db05aa666a3ed29144f8236cafbb18a7c72cfa780d87441a1f9a657669b89de4e96100c9369d3dd9f55909d647c30106b72cbbc6054c172cdeecda486f1ac80ec159a95b55719707bd2acae58e1c3f0344dfc15702cd9dd1bd50289c6caad82fddea98e0d97fe48d146b32ea5662d9288b9ae76ec03dded849d11faaa64df15119a446f52dc096f35b114c45fce00f6051669a238aed88ebcce9a237974699bfaa36a98548d78758d8bbe2e0ea9f5f0fc8efa4aeebad97442fb91f21ec0f7d24df65bbd67e13dd1065833b9bc429f9854036d163448b518585758ad0b03639c1766a735dd2642084798cdfdfce90104191cd14e5ca6238c110b49887b4de46d25ec7c84380e9ae4a5913fb3bb19d1f66ed83bfc9741bdb5ab362bbd75f3861feee5f0d4f6f91d47cf87c4b89d81410670d3f3f47433ec132b480d65a6ff152ea9db889bb82400e283a10c08275d4e83e493d6610a2025268bfef0c542d280a4c208c73830f5418ea0c5a98ec3752ce8b0028f0ff0d8331ea68c12c09875cc945edd03ac211b2a7b7f449cc5e0b6817b6f95c5328372e23f815a994cb207bfa94c4e8b696314da570f90e3caeb28e06f18370971f0f0eb03dc869a70f2a7b4e5fd0d9bdf4fbeb7c5d8e65543c2f587f22a965f1de5ea871e89055be3fda5c6bcf5677a84d9bd0973fa67a6efe739e205f04274dc4cde14a83e859fbd2681961ead1cbbb1e2074e1c5e616d4f224ed4ebe29920e4a6dca1da6bf54ad650539f7e605fb5ab1e0e8cc8c35ae87e7eb974accf9a5551a8b4cc8aaba4927d7085bbfe4ff57893e1ccd20b60acf2c68a26aa3f203d9641a50d8a8c27d03af6f0643376cbb5ab5032e001f5f01a23cc23cccb5ef7253bb52e119d79cc29e5a214147056a739882a300ab49d03625d1c266a94dbe548177cb310544dcdad7661ec9f8a6e6469c79bb73d51a35629914b85321c18b69625936b6e089c444ac507d6bb4fcf44499c4f60918af5d918226d11e63c8e7f799870fe39069868ef9768ae53f49240746505735f8558defe2bc6f8d27264375a776739651a8c95d0897d800fc8b4f50146c6e2ebf641a86ae12e8de43ecac586f2115c827e90cdc84b667f094bf8fdf750a8c59edc2d01b5a5a88e2cba85a2fc69fd17714f0e679522c3bc2c2a5771f4d90647b8af9af32a7ac61f68838015c5ab0dc40f33a3bc0d19eb8b6d14df13835cf238111d1e9ddbf94f0eb07c6e85fd7265324e35ffe862ef3904275e4e7818ff652aa6c4e1054cdee40b6c608bffa874729de75506454b051007260de5881d172c784deeeba7cc74faa40dd64b16129741037452b52c85fb7e0b0397b5f9080590e7703f76fde6d8a2e6c504253c3703959ff017a04894f41dadd1460b1920956a84abbe7b42aacaa30207a742990496193e8349f28c8d8bbdeb7908e0812cfbed3000ff3f6339504a9447a5f3a5d57d5df17fd4d8dfc3a932ee79d78f40e0e1dffea2389b2d6aec2680d5194121c046ec0e43491c5695cb7104d0801c8a1caa5e350272b7953cb7dbcf95a568f0435a0c8b1369c9372127f1f9581e1d81d2fc3bfad334842209406d6b996ab5484669255d1375d3d3610b233513dd11ec24950303fa80c36084e0b050226325fedf9be4eac65009ec476bf4eea02cfe4eb9c91fffa23e0d6ad8ce84c26ef785511f74c1634adb38bd00479cee663c75ed92809f72be50aef0dbf41e1f27e296a4cd9381ae61c6732a3c2c6b571caf22cd2d276059fc28fedc1614f8060a95e3a63646434c9de9be0c82dbfa5ff2cd43d845b4725436518d511d7b9576f359d4a1a35b17b9322568d5c4418736e82cdd6bd6cf06a01a254dc5ed296b42179b0c7f4f682a17dce851a97709f4eb38e27c8ecbba9113f6b6dc28e3bdc07facb60101ff789c4b11a97c5bb6ed8e316597eacc279593d90c4c3997de8ef3f51e0cf3208338e8b968ebebb9fada70a13c7aa282ec17e4a27dc0dc2a39478335bec00fc24f008b17accd652596c443e02326e7320e7d8dca36928d247fdfeb8dbd0d9754c4577a2d96ab0af59e55708503ab75661944fd36d716a2f20a36f65d62e0382a9446d769247dbadb4fd5cd0ee2b670cf26250808b0f724e5df0acf6dfaba98bd6926585c24ab65b66143b1b19546f34529fe0a727ac9aed83e2560b3bbaf4475b05c46378fab36431e46068c53cebf478de08f57d3cc10a4ea1fb4c3b3f4ce2cad7df0e966c2355fd039ffe73d792c9b4428e88bccb0cbbc97553a657fb2dcacf7283de743f985edd77d99f6b200b1aac8c16c7c772da1c3efa953940ddb348cfc3439cc2d74ad5d9f4e10b4aef5bc925cb9ff8829c8728b9a9641f79dccf1a3305055b9bc4bf0062e443802365595b760fdbdc2135891d23b2abe8c06d761cc8c4f65a606a6f2b08c6b21fc91b900198481af9ee51c64d63f3199bfe52709d72ac119d2e864e78d03be4c29c1595fa3a5f37aa00e8d16b0f48fea19205d8a6116727031cbc4cdd14ce40693a1d78c5e29356f95ac07f6e70d16bbabf76e6b7af2fc1779bdeddd355dcfde420354dd7ff2d627d42563d493b1aa1e2b32aa25ecc4885c4686fc49e949e50216702aecae129319273aafd15e24e31e197cf5b55fd26bfaaada7da25551a98643e32878d60da0646421154071052a61c565390bb0ef14a56a7234e757f1a10e0d1dce5f2784c705b5d97b62f023753d210bf8646472ad89d664e94cfcecc6e9c02404ddbeba496e79c201cc9c440a780fa917bb806fb8bd3fc72fad62b788af885487b41f25b8051bf942d497ee895087fe2695e328cd7d7654cf08ee157986c3fd47939daef744d5a9ccd6af87382d70eedbf4291d8fd328e9496e77f7ae1dba3b709c1ca8054ba0e09039a626db06bebcc859fcf97819b446bd358fee67b0175aea2e7d78aa8704d72213952d162bf65e5a9b58600e164ae9f5396271cdc4016ad2eac8cabe9a39bff7ca05ddfc13419b88ffe7ada5cfe68b9613ee7f1665cc083658a84e4cfd91f9d026950e2fb3adf58e8a39884afdce6bc7fb0436ab761608c595ec0d9a46c2da005f68d8008cdc4fe04977dbf929fd44457e8ba1132cf77ddbf3d3de29e6455f5b4ef34e412c71e40576aad4fa4f56dd89db538d661709cad57556d64565fcdd5c44cfef6557588e84c29447051e9c346e4b3e5aa15a92f22534aaed54db55ef8387167892066014db4be246d8639b4c95fbafba07c1a00f56c81206e9a82b3933b4cd80fd5ea5a00f0fafe3042b44290bd8e363cb81b0f8623383d9918d48a491c97a80855aa98b1747d7e33144c724d7a7a2035159aae0cbb9558eaa30ab983f0aac4b2f071c5164062e4fb2fbb118e0809d9ec3fc32cfbc98504a2579779c17dade94c8aa4fcaf0128c7c5669a3bda95ac224e787e88071789956c179cd06359135d12375ca1f987f70dfdd04e3e373d56a5c7107c4a89d021fb80b8e65578bf6262f0ad9f3c60ebe96eb1dd68bf0609836616c310f2404b6abfed104f195c0f3e0d5716d156bd4c260a9385b254602c61824949f029e137c8f7b03e327cbf1c021333db0f70e19fc9889c4c40e4f82d8a4dcfd29c23bdfb3ae2a72583284110da71159c7c1485d35070002532af9f14114077c566f1ebe2c96713d5bff3201192a415dae425ef5d1a08b1adc1d0fe945eff559acc9301c0b112be3fef11348414d3242ec1654f40ce6d6c4cdf306d184e46fc8a24598d5f17c20f493a35a77570b8da1bf8e29dddbcea70a1e81ef946270e4122c097c8769c4be0c4c01e6b8ac040c6fa7689d16b5496249651045f3ce8317a3601fb7300f316cf37a50d9314f3e637ff87bb327e91b713ba0697825a0fcb9b7efc5f6657d28224fcb426066321aa36e61325a9d7d6064edb9a403f98b6fd45c602aab72b18bbcc890a0a01452d675da427594783a17a493072b605f51a0d6598f38e3e104a22904a892df685df1774b5bc92d660628c737f327cdc96d91381f37b5536c65a7cfea89009eb3953af6ec582351a05c53b37e27aedb52ea742740b42a5e59c6748471e48fd175044988b0844cf7ff88977a2f9b01107eb5e2c70c272f5f199e5cb5d37f56c8a10e9b027d2482866c1f2e229aa24ff28e55215d708fe91c6866bcb84ff1f6a954c253fda54c8ba96beeb58a853e23da5fb2af6b4239cb12be1225f17aed4dec24f5f03c3d9f9db2c64ed9f616533bcce5fd8f343119d359daee9ed88798e7dcd5e8bfcedc1adf942c0b587629a10f0d061a0de9244f91a9338954c65f557bace5d78956815b56a19885119e48ae49094b8c33a7e01a6912152a0692bb83b2a1c08cba1391baf90d8aad4609194648f613834ef406927c70b6db111fa1de2f17c5594409d911fce48ff7154d8b3de1990d27266392c64e754deddad4e596a0179cdd2a695a81cd03f3217ea95553858f9f3633db6d4b5e2c9cd8e62187f5131a65f3e882db4160b951f7a40678cfb63a7904148dc2d76612763dedd7db9b0e353c73a003666a8ccf68c9c26e09eb6f478119f8e6610b67fb0fcddefac73aaa69d7fc55658515d747ac1acca9d6969d8b424724240ecfef10c1013dd7810c621872414fae1db3aedfeb49af240bb8f8d2ac9746c6b9868b7000b506a66efc78a996bab97c0dd381695db668420aa4c3df913d2d8f05856f012463b92010599f9f48d50f942dcf20e4b8a971e3055c818ced7f9c6824a121793fb94749d52b0af8ae7d9904571a298d13d1ff6bf430dbcefa37bf2284bc2abe2cab1f08e4c1520259541b955f00d4a3f60faf7306e6be32979c64571f92f360dc033602f7791647dccc0350fc9afbc22ba5e335b3f249ebae7696c179d27734ea5df70de2f9796216105a0f0083acf935138b65452e3ea4199aea6b84d2fe9679d3a8f3744b334d3b2c167d52576a814d47eac03b51cfa1a49e59c91af79a3166a3b5c7e92654e0c9a3bab35806be253c0e0daaa0734b60a58563b7eeebddc7cd9989065af3bdd2b3d71d98a92b176fdb4fa49b19d58865c8955875adcf15ddddb416909b6ad3626251e0a7f5e3a315799dc28601cded056d8526e830434ce57a4604ffa54b2e48b1db125a4a62f523f5471fdc57754bc94ed50b2ebf149987d4e15fa05a638469d35bcc8925fbc9917f64d39edd04c44f387f10660546f7a860fb2aaf020138e183e25990b6983e8362b006be68c5047eff138f806c2ca00991765970df23cbc607f570e3a7051ced4fd514c7d8b1a6b8b56c5780656f8021e83dd7283db3585c0f8a558f2832e53609d9c7e47f8c084893958fd3b40fbb2901dc05316b06d7fcaa693c1816f08da1fee96635c00398d161b496030abfaa3fc78249909f4bdfad91198bb68d66a46c4392af7b2cef8bf53ef5309f320fd42e928aad3e09d6802fe80e94a1b33a39d0f287db6dbd6d9ed92dacf9f5eaefef84e9210a6decab2482a4f27636657d7dde88853c9720cd35243ab27d0bdfc3ba93c246046b52636086bf1dced74de7cabcedc72a422eca66abdd5a55df85f56b8a46bef37b76d2fbe7831eb25666b47982c1a4d32b466e017b2c4dd46713e7e80d988788ade0e67b80a5c9e2549d6ac7e4edab840b0ff2d73a01c689ed2a8f0536e1c638ef02ffcc505227c482052d602d128c88d2f35eb5628918f642e58ae1e0cc584487474d8547cc651656a95a7c34be40db47ff5f5ec39ce38f2e91cf1907d2cdd5632caa1c7c3e3788354da8be10b30c1af7e3dd867b34489bebde3b9520339a745cd3cf4f39bea18c0cb24bfc3cb9530ed9606e0c45fa889f766e37eda001e65f908b7d56081d3232823c66e643e16ca0c371d7d96fde28218830b608833c80ef9e684bdfb72ceb5a13104c88f0538310d37f7c4fff37fe01f2d6d6d713120941bb88ce97151f7c7f5e0fb7cc4f48ce2b52dc9f40c1e4b0d2ef175df160c1d4b0fd7563964423145c3eb0c550d726452b9d39cfe69c28c690ac6c62aaa2e06b71c00acee28bd7546aaa92d8ca6850a5665befaa04b7da7b5dea017ead52efa0f8226cc9d3bf0a713f6c4a5f7034574b78ee3373ba3bd62108b11085f648b3da973700c9716328b09674bc416e419887c027e29a308bdb544eaaa694048edbaf4a13f76d3fcf16d0e83dafddee664f6a1a52a1b9020e4b477184ccfd8ec5145743d789b3837a54b4560c943f2b8c9935daff2109c52964471abe6404e820422f06e34778c72afedbcb1902230070d105092f8f804d1e91c8b50baa7e2332ea8a69a01b3065d19f80786d2e4f7792ae19e8a387230bf2309c3362b011009c7ed9d36f78ede0581f3e04933f8de18f32e3fe03299ffeaafac8260f649f5b4b55078b4f846c505a6d0ea06ee7591b05b993d4c4b207409080569fb8722adcaed3a33b2a3be8a163a18d75e49085dc4b71bafc9ea96c360621da2ae7db63ee4292aced699033f24740a1280271211ad3b15decce0799d198b3ec0405304c2bed18bfc5abfe061aa80241d11aa2ca4260d6fb6e0e519648c5e80a18703573fa7740d2a642499cd491db557ff6020429d049fe15b5d7e4bcaf26639a24e2be66336578eb5e4be866d7c62dd2d4dacc45af0cc4f6a469c11d6260f00f11470e2a2691d4bc37fac71a0a2900ed9cad3371e928b070398086a64b257ee4ffcb108b976379ee1d513f37f0a3d2c60d91a8092e61b10ff8352eda86e7b4d988d288b22145b657d5382dceca29f3ed75266ad16897bdd129b6cf9348cebe28a79a37b8c0bb8b7e8c27269d242373df4fad8bb12d4e6600c1964abd1323da59577b45a57886a565632ca5eca0af00da3770b0120441f181eb915252c431726e9d132e08f1558bfeb181421a8fd61e435e2282848af65c4389d484902f7d691f95f84c22ad418b13fe06f216bb1c68edfdaf5f97424bb853eccd489f4bb6023e121f9e16b8d5d5eba687038ef8cd83e3cd7ddcb7bab5600367cddce80dd3cfd58e3f1f20d575e9d2df39aca88eda1a1b7ed1575a5e3a360e0767a7c77a817c2956c2579a3135b01e605ca7a08167c54aff172a8063c1db587103beae26aa2e71958f764272e3ffb84994453b348081c17d2681a88464494cab63e753775325b9c9618a5d4f81ddb5feed403fd73622c9018479c2a5f9ea0f1058ea528a43f03c09046d23ce96192b23cb8adee6a1e25d63978984cfca615ee0e34a073dfe57be7c0a50e4cfad5dbd0756470a862a0e35f18b8372d0add1d5f69012e7c7226c924cc1e5f223820380a02897692e48896993a1891aa4d81913d88b3484f61a6a3b79ddb8b33ba75261e6c1c7ed02d220cc3a8bf35bcfa5ddf3e8e5524e0c7180d5c61a0bba25a642b75ac641607f4c176b48a868c972b84c955294ffa5ab374b284ecdea4c04a3cd6af4cef3997e3bcf48cdee1c3b2863405547f945effbc345ff717547af0cc44e177d70b06c5b5cebf020cad8b0cd1dd4f1c81e2797f6b888228c08e17de5b9f35884e9b77f42b0e3469ad0a3389ea4030ce88bf0891a227af1adb50417a8b1fe1f33a9784eebdb2e2746ce4fbf222d6f6b645e7bd4df5f46183192d1ee34417cf50c82e4f4f6c4532ab50fd90a1b74c8a7f14b395b97b017870af390d2f8cb3e45b419a44bba468cdf79c992343c229b1ae4aaeea9102e111b4f6180b4f30388f7994e8b75f141afb747e810213279924b20956b8ac04017e5b2fed9f59e9985ae8210a92252a2cbcacb11f8a3f759e331ca22aba65c98d7dfbcb4a9c2b54873fd795276c2eb29136762c058aebc62b1907d1be86565326b41898d3cf0e25beb14f1ff06725714dd7bbf4aeadc2b63d23b9564464ef94928baa5863a7481bf997c4da7af2ae29958bb7e5b54536cae063f2289f55c8db96c0cea0d493f62ebe538c5d853907c54d6b59f2b3295d67fa7dfcce3c4c8615ad3dbd7588f33aae21c44ad40b320dc311847db6474e396fbc3e3c06f83c636348468db27bdbba42478e36a7902a62f56b9b2e0fdbb5c4f91af9f0950845e06c3f6b8b49932eb950d209206c2bb8e8b6dae856be50144ab580932db8941d99704b60ff6f45f4e011327100139a4afc6ffb93ce3e0362a02fb02568eb38b5877db44ab1b88b93d207011892dfa967477c2c83d2526999b4227608407d59a219c1a677c22891b37de1920a0e502966e0c6b8c235c6267f66d7d19c0f4344a131ce70e941e983991fcb0dbf04f7a0ff1201a6989b1796f083c251f09cefe6b949a5bbd4a82022a8e72eb030eb0a3ddd9a5336eff778b8d81ea0521e21e46b3b2a6de8a8f3ea9ad7ffde586d82830478c4308671e1cbf77b15a7841fad7b4501aafb73351f7b7b294cd1ee12bce65a08233b30a186168498d1d17cdd34377ff444d992756a66b39b6818509f97b5be05ce1d946746c1296dc8eeb8d52feca1172e55c4fd87a08aa00209df4f104c4c046d3984e534ae9e2bd72acaff5b8f04d66bb77d7f877c657c3f27dfbed4002cf2eac94f2bb26f5748692519b07071b3b6bae85c8f53584b3a1223760d371764c9be07be0bd803b6d50533d715d3935cf38f741d9b4221241116126e6e80f30776468ff288226b8aae10ab7ae0dab0c36d9876981125b85a6eb9dd7b5b2086533198b3439fa77944c89c8ef2a54290a54a941aa15c5074132996be2250600b2cd9da40ad8839cabd7a82c4a8101a3e5379f63884273dffd899a9f73f7487ae536ad2425d709b35ae7fcc9158e2df737e981b5f93b056cdb5456439f1e286de2a971626fc1d1cca0e0ff50b4df4932ef116ef365339efbdbaf6a34dd8db89b6bc0ec9ca8f5a09758abe13d3a317e0a4a6277294513513095812e2c564b34d9757c910011332c9c4c803f1601629d1e98fa683bff5191fb605dd21de0f406c2e832eea9fd01c1fef1a3a447549c6f6c4fa13a19984cf71bff90fa24ad1aa1d0e4fe5c1a05cede9c51ce48218e26f90af0a58fb23c4d7997c2dffcea0424c5797b6ae6c6d23d33adecddad9bd3b1fc8102f596bdcce791d26a991c9e1f6404d9187895c89b0602889dbdbed4991b20546dfeda135d6bcd4e48662900cd05af0cf4a36f6b80d8c415c867f53dfc46d6ff3c6d24b22ebe7c98feffd0eadebeeae223d2fff61c06a4e88419b59cdd58e204a41a78e65a01989ae99414d7183fc7057b5057b7340dabb807a3a0d996c2a43a8c2386f6393b07b9a33df9750007f769757af65edc36145391e852bc33a37f2e5f79ede202cbf6e5f20db3d6500106eaaa75b252fae93fc4f2c263f1adf25d35c585e7419384c556a05ab39dc52232d15fcfb71e374a2145661fc95be1f6beab48ac5726603e85c5ed85ccd58258dcb38d125192494cb96bb72932640ddabf628bea832089ff789f5fee8ad44088709620762fd22033662e07144dfe3d897184ff15e6d8ee2ea0f3451c0bd2b78582e662940d403fb7bd5a33b1a78273e6e52fb3359cbb81eafbeb347856abc8baeaa265196add014842ad0af2b921efe36e767a891b4af35bbf0502d4a292c9dff47fe74649efa6d9945cf2f3dffd9240c3fa62e6134296c3cd80f8da0aa81cf3cb36601ab159ff78e0d8d7fd2ea9eb8d02fb93a4f4c36f977f8779d526860028b985d601e15c518b31c90e5e5b576f2a5ce63c1728745f7a95f4db17656b1d347517684ac75745aa69e3fbdc111c785e78d95ea575fbb777c4f8d121c854728891a9a9bbcb9fefe80198743087cc19b43b4261ba3a452d77c49093df389745db483f5d8566c090c1ada6b58fb43e76621677b45ea46e1e4c61e9156a57d61647de4681fd692505a93274983f312c78ce73fc11c8c2bf4354712c5ffb37ceb9fdf1"), "big")


def _is_prime(n):
    # Deterministic for n < 2^64. Callers only pass odd n > 1.
    if n < 4759123141:
        bases = (2, 7, 61)
    elif n < 2152302898747:
        bases = (2, 3, 5, 7, 11)
    elif n < 3474749660383:
        bases = (2, 3, 5, 7, 11, 13)
    else:
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    d = n - 1
    r = (d & -d).bit_length() - 1
    d >>= r
    m = n - 1
    for a in bases:
        if a >= n and a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == m:
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == m:
                break
        else:
            return False
    return True


def _brent_factor(n):
    # One nontrivial factor of composite odd n (Pollard-Brent).
    c = 1
    while True:
        y = 2
        r = 1
        q = 1
        g = 1
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = 128 if 128 < r - k else r - k
                for _ in range(lim):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd(q, n)
                k += 128
            r *= 2
            if r > 1 << 23:
                break
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
        if 1 < g < n:
            return g
        c += 1


def _factor_generic(n, out):
    # Append the prime factors of odd n > 1 to out.
    stack = [n]
    while stack:
        v = stack.pop()
        if v == 1:
            continue
        if _is_prime(v):
            out.append(v)
            continue
        s = isqrt(v)
        if s * s == v:
            stack.append(s)
            stack.append(s)
            continue
        g = _brent_factor(v)
        stack.append(g)
        stack.append(v // g)


def _batch_factor(items, results):
    # items: list of (composite value, origin). Prime factors are
    # appended to results[origin]. Brent's rho runs modulo the product
    # of up to six values at once; a split part that stays composite
    # keeps its place in the product, the other part is queued.
    pending = list(items)
    while pending:
        group = pending[:6]
        pending = pending[6:]
        vals = [v for v, o in group]
        origins = [o for v, o in group]
        P = prod(vals)
        y = 2
        c = 1
        q = 1
        r = 1
        while vals:
            x = y
            for _ in range(r):
                y = (y * y + c) % P
            k = 0
            while k < r and vals:
                ys = y
                lim = 32 if 32 < r - k else r - k
                for _ in range(lim):
                    y = (y * y + c) % P
                    q = q * (x - y) % P
                g = gcd(q, P)
                k += 32
                if g > 1:
                    i = 0
                    while i < len(vals):
                        gi = gcd(g, vals[i])
                        if gi == 1:
                            i += 1
                            continue
                        if gi == vals[i]:
                            # Whole value divides q: backtrack this batch.
                            ni = vals[i]
                            xi = x % ni
                            yi = ys % ni
                            gi = 1
                            for _ in range(lim):
                                yi = (yi * yi + c) % ni
                                gi = gcd(xi - yi, ni)
                                if gi > 1:
                                    break
                            if gi == 1 or gi == ni:
                                _factor_generic(ni, results[origins[i]])
                                P //= ni
                                vals.pop(i)
                                origins.pop(i)
                                if P > 1:
                                    x %= P
                                    y %= P
                                continue
                        orig = origins[i]
                        keep = None
                        for part in (gi, vals[i] // gi):
                            if _is_prime(part):
                                results[orig].append(part)
                            else:
                                s = isqrt(part)
                                if s * s == part:
                                    if _is_prime(s):
                                        results[orig].append(s)
                                        results[orig].append(s)
                                    else:
                                        pending.append((s, orig))
                                        pending.append((s, orig))
                                elif keep is None:
                                    keep = part
                                else:
                                    pending.append((part, orig))
                        P //= vals[i]
                        if keep is not None:
                            P *= keep
                            vals[i] = keep
                            i += 1
                        else:
                            vals.pop(i)
                            origins.pop(i)
                        if P > 1:
                            x %= P
                            y %= P
                    q = 1
            r *= 2
            if r > 1 << 22:
                for v, o in zip(vals, origins):
                    _factor_generic(v, results[o])
                vals = []


def _solve(nums):
    uniq = list(dict.fromkeys(nums))
    results = {n: [] for n in uniq}
    # Strip prime factors below 1000 from every number in one batch:
    # gcd(n, primorial) = gcd(n, primorial mod prod(all) mod n).
    R = _M1000 % prod(uniq)
    rems = {}
    for n in uniq:
        rem = n
        out = results[n]
        g = gcd(n, R % n)
        if g > 1:
            gg = g
            for p in _SMALL_PRIMES:
                if p * p > gg:
                    break
                if gg % p == 0:
                    while rem % p == 0:
                        out.append(p)
                        rem //= p
                    while gg % p == 0:
                        gg //= p
            if gg > 1:
                while rem % gg == 0:
                    out.append(gg)
                    rem //= gg
        rems[n] = rem
    composites = []
    for n in uniq:
        rem = rems[n]
        if rem == 1:
            continue
        if rem < 1018081:  # 1009^2: no factor below 1000 left
            results[n].append(rem)
        elif _is_prime(rem):
            results[n].append(rem)
        else:
            composites.append((rem, n))
    if composites:
        # Same batch trick for prime factors in [1000, 50000).
        Rc = _CHUNK % prod(rem for rem, n in composites)
        rest = []
        for rem, n in composites:
            g = gcd(rem, Rc % rem)
            if g == 1:
                rest.append((rem, n))
                continue
            fac = []
            _factor_generic(g, fac)
            for p in set(fac):
                while rem % p == 0:
                    results[n].append(p)
                    rem //= p
            if rem == 1:
                continue
            if rem < 2500000000:  # 50000^2: no factor below 50000 left
                results[n].append(rem)
            elif _is_prime(rem):
                results[n].append(rem)
            else:
                rest.append((rem, n))
        composites = rest
    final = []
    for rem, n in composites:
        s = isqrt(rem)
        if s * s == rem:
            if _is_prime(s):
                results[n].append(s)
                results[n].append(s)
            else:
                final.append((s, n))
                final.append((s, n))
            continue
        t = round(rem ** (1 / 3))
        for cand in (t - 1, t, t + 1):
            if cand > 1 and cand * cand * cand == rem:
                if _is_prime(cand):
                    results[n].extend((cand, cand, cand))
                else:
                    final.extend(((cand, n), (cand, n), (cand, n)))
                break
        else:
            final.append((rem, n))
    if final:
        _batch_factor(final, results)
    lines = {}
    for n in uniq:
        lines[n] = " ".join(map(str, sorted(results[n])))
    return [lines[n] for n in nums]


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    name = os.listdir(in_dir)[0]
    with open(os.path.join(in_dir, name), "rb") as f:
        data = list(map(int, f.read().split()))
    nums = data[1:1 + data[0]]
    text = "\n".join(_solve(nums)) + "\n"
    with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as f:
        f.write(text)


main()
